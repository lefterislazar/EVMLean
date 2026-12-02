import Ethereum.Block
import Conform.Network

/-! Executable checks of the default and explicit EVM execution chain IDs. -/

namespace Ethereum.Conform.ChainIdTests

open Ethereum

private def origin : AccountAddress := 0x1000
private def caller : AccountAddress := 0x1001
private def callee : AccountAddress := 0x1002

-- CHAINID; PUSH1 0; MSTORE
private def storeChainId : ByteArray := ⟨#[0x46, 0x60, 0x00, 0x52]⟩

-- Return or log the 32-byte word at memory offset zero.
private def returnWord : ByteArray := ⟨#[0x60, 0x20, 0x60, 0x00, 0xf3]⟩
private def logWord : ByteArray := ⟨#[0x60, 0x20, 0x60, 0x00, 0xa0, 0x00]⟩

private def nestedCall (opcode : UInt8) (hasValue : Bool) : ByteArray :=
  -- Reserve 32 output bytes at zero and pass empty calldata.
  let buffers : ByteArray := ⟨#[0x60, 0x20, 0x60, 0x00, 0x60, 0x00, 0x60, 0x00]⟩
  let value : ByteArray := if hasValue then ⟨#[0x60, 0x00]⟩ else .empty
  -- PUSH2 callee; PUSH2 gas; call; POP the success flag.
  buffers ++ value ++ ⟨#[0x61, 0x10, 0x02, 0x61, 0xff, 0xff, opcode, 0x50]⟩

private def nestedCreate (salted : Bool) : ByteArray :=
  let initCode := storeChainId ++ logWord
  let initSize := UInt8.ofNat initCode.size
  let salt : ByteArray := if salted then ⟨#[0x60, 0x01]⟩ else .empty
  let opcode : UInt8 := if salted then 0xf5 else 0xf0
  let createAndStop := salt ++ ⟨#[0x60, initSize, 0x60, 0x00, 0x60, 0x00, opcode, 0x00]⟩
  let initOffset := UInt8.ofNat (7 + createAndStop.size)
  -- Copy the init code below into memory before executing CREATE or CREATE2.
  let copy : ByteArray := ⟨#[0x60, initSize, 0x60, initOffset, 0x60, 0x00, 0x39]⟩
  copy ++ createAndStop ++ initCode

private def world (code : ByteArray) : AccountMap :=
  (∅ : AccountMap)
    |>.insert origin { (default : Account) with balance := .ofNat 1_000_000 }
    |>.insert caller { (default : Account) with code := code }
    |>.insert callee { (default : Account) with code := storeChainId ++ returnWord }

private def expectReturn (label : String) (chain : Option Nat) (expected : ByteArray)
    (code : ByteArray) : IO Unit := do
  let accounts := world code
  let env : ExecutionEnv :=
    { (default : ExecutionEnv) with
      codeOwner := caller, sender := origin, source := origin,
      code := code, perm := true }
  let execution := match chain with
    | none => EVM.Ξ .cancun accounts accounts (.ofNat 300_000) (A0 .cancun) env
    | some id =>
      EVM.Ξ .cancun accounts accounts (.ofNat 300_000) (A0 .cancun) env (executionChainId := id)
  match execution with
  | .ok (.success _ actual) =>
    unless actual == expected do
      throw <| IO.userError s!"{label} returned {repr actual}, expected {repr expected}"
  | _ => throw <| IO.userError s!"{label} failed to return"

private def transaction (recipient : Option AccountAddress) (data : ByteArray) : Transaction :=
  .legacy {
    nonce := .ofNat 0, gasLimit := .ofNat 300_000, recipient := recipient, value := .ofNat 0,
    r := .empty, s := .empty, data := data, gasPrice := .ofNat 1, w := .ofNat 27 }

private def expectLog (label : String) (chain : Option Nat) (expected : ByteArray)
    (code : ByteArray) (recipient : Option AccountAddress) (data : ByteArray) : IO Unit := do
  let accounts := world code
  let tx := transaction recipient data
  -- The execution entry assumes transaction validity and a known sender.
  let execution := match chain with
    | none => EVM.Υ .cancun accounts 0 default #[] tx origin
    | some id => EVM.Υ .cancun accounts 0 default #[] tx origin (executionChainId := id)
  match execution with
  | .ok (_, substate, true, _) =>
    match substate.logSeries.toList with
    | [entry] =>
      unless entry.data == expected && entry.topics.isEmpty do
        throw <| IO.userError s!"{label} logged {repr entry}, expected LOG0 of {repr expected}"
    | entries => throw <| IO.userError s!"{label} emitted {entries.length} logs, expected one"
  | _ => throw <| IO.userError s!"{label} transaction failed"

private def checkCases (chain : Option Nat) (expectedId : Nat) : IO Unit := do
  let expected := (UInt256.ofNat expectedId).toByteArray
  let label := match chain with
    | none => "default chain"
    | some id => s!"chain {id}"
  expectReturn s!"{label} direct CHAINID" chain expected (storeChainId ++ returnWord)
  for (name, opcode, hasValue) in
      [("CALL", 0xf1, true), ("CALLCODE", 0xf2, true),
       ("DELEGATECALL", 0xf4, false), ("STATICCALL", 0xfa, false)] do
    expectReturn s!"{label} nested {name}" chain expected (nestedCall opcode hasValue ++ returnWord)
  expectLog s!"{label} message transaction" chain expected (storeChainId ++ logWord) (some caller) .empty
  expectLog s!"{label} transaction with nested CALL" chain expected
    (nestedCall 0xf1 true ++ logWord) (some caller) .empty
  expectLog s!"{label} creation transaction" chain expected .empty none (storeChainId ++ logWord)
  expectLog s!"{label} transaction with CREATE" chain expected (nestedCreate false) (some caller) .empty
  expectLog s!"{label} transaction with CREATE2" chain expected (nestedCreate true) (some caller) .empty

private def checkSystemCall (chain : Nat) : IO Unit := do
  -- The beacon-roots system call runs CHAINID; PUSH1 0; SSTORE; STOP.
  let accounts := (∅ : AccountMap).insert BEACON_ROOTS_ADDRESS
    { (default : Account) with code := ⟨#[0x46, 0x60, 0x00, 0x55, 0x00]⟩ }
  let state : State := { (default : State) with accountMap := accounts }
  let block : DeserializedBlock := ⟨.ofNat 0, default, default, default⟩
  match EVM.applyBody .cancun state block (executionChainId := chain) with
  | .ok (next, _) =>
    let account := next.accountMap.getD BEACON_ROOTS_ADDRESS default
    unless account.storage.get? (.ofNat 0) == some (.ofNat chain) do
      throw <| IO.userError s!"chain {chain} system call stored the wrong CHAINID"
  | .error error => throw <| IO.userError s!"chain {chain} block body failed: {repr error}"

-- Public fixture keys 1 and 2 sign the chain-324 authorization and the outer transactions.
private def authority : AccountAddress := 0x7e5f4552091a69125d5dfcb7b8c2659029395bdf
private def signedSender : AccountAddress := 0x2b5ad5c4795c026514f8317c7a215e218dccd6cf

private def authorization : Authorization where
  chainId := .ofNat 324
  address := callee
  nonce := .ofNat 0
  yParity := .ofNat 0
  r := BE 0x1e253943229ee22db4c067720aee740654d1c51633f5eb8d411bec88ecb433b0
  s := BE 0x699ea145ca974f698a3ed90220861b7a8d365028a5894ae479a0c2ab4b00d3c2

private def checkAuthorization (chain r s : Nat) (applied : Bool) : IO Unit := do
  let accounts := (world ⟨#[0x00]⟩).insert signedSender
    { (default : Account) with balance := .ofNat 1_000_000 }
  let state : State := { (default : State) with accountMap := accounts }
  let header : BlockHeader := { (default : BlockHeader) with gasLimit := 1_000_000 }
  let tx : Transaction := .setCode {
    nonce := .ofNat 0, gasLimit := .ofNat 300_000, recipient := some caller, value := .ofNat 0,
    r := BE r, s := BE s, data := .empty, chainId := .ofNat chain, accessList := [],
    yParity := .ofNat 0, maxPriorityFeePerGas := .ofNat 1, maxFeePerGas := .ofNat 1,
    authorizationList := [authorization] }
  match EVM.applyTransaction .prague chain header 0 tx state with
  | .ok next =>
    unless next.transactionReceipts[0]?.map (·.statusCode) == some true do
      throw <| IO.userError s!"chain {chain} set-code transaction did not succeed"
    let account := next.accountMap.getD authority default
    let expectedCode := if applied then delegationDesignation callee else .empty
    unless account.nonce.toNat == applied.toNat && account.code == expectedCode do
      throw <| IO.userError s!"chain {chain} did not handle the chain-324 authorization as expected"
  | .error error => throw <| IO.userError s!"chain {chain} set-code transaction failed: {repr error}"

private def checkFixtureChain : IO Unit := do
  let config := Lean.Json.mkObj [("chainid", .str "0x144")]
  match Ethereum.Conform.chainConfig "Cancun" config with
  | .ok parsed =>
    unless parsed.chainId == 324 do
      throw <| IO.userError "fixture configuration selected the wrong chain ID"
  | .error error => throw <| IO.userError error

#eval do
  checkFixtureChain
  checkCases none 1
  checkCases (some 324) 324
  let largeChain := 0x100000000000000000000000000000011
  checkCases (some largeChain) largeChain
  checkSystemCall 1
  checkSystemCall 324
  checkAuthorization 324
    0x10b8d5c468b121cf8d6f1648417868c76ea9bdd5ee775dc25d6c8d9b02bcf369
    0x4a2a0dbd49ba22f2c7422fb36dfcfb8e908862fd19fa85eeb2f9482e36207281 true
  checkAuthorization 1
    0x2f503522d2e031c7be352e7f49a2d0e9e0fec9405eb200a4b07d25ea3cbe0ebb
    0x76cd7ddc2b5bda13a8bffbec55b550401a607c7958b84e5703954be3a2564a30 false

end Ethereum.Conform.ChainIdTests
