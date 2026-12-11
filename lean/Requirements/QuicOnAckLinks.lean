import Init

namespace Quic.OnAck.Linked

inductive ISA where | arm64 | riscv64 | x86_64
  deriving DecidableEq, Repr

inductive Kind where | branch | call | return_
  deriving DecidableEq, Repr, BEq

structure Transfer where
  kind : Kind
  site : Nat
  target : Int
  deriving DecidableEq, Repr, BEq

def signed (width n : Nat) : Int :=
  if n < 2 ^ (width - 1) then n else (n : Int) - 2 ^ width

def bits (word low width : Nat) : Nat := (word / 2 ^ low) % 2 ^ width

def readLE (byte : Nat → Nat) (offset n : Nat) : Nat :=
  match n with
  | 0 => 0
  | n + 1 => byte offset + 256 * readLE byte (offset + 1) n

def target (kind : Kind) (site length : Nat) (delta : Int) : Transfer :=
  ⟨kind, site, (site + length : Nat) + delta⟩

def x86 (byte : Nat → Nat) (i : Nat) : Option Transfer :=
  let first := byte i
  if first = 0xc3 then some ⟨.return_, i, 0⟩
  else if first = 0xe8 then some (target .call i 5 (signed 32 (readLE byte (i + 1) 4)))
  else if first = 0xe9 then some (target .branch i 5 (signed 32 (readLE byte (i + 1) 4)))
  else if first = 0xeb || (0x70 ≤ first && first ≤ 0x7f) then
    some (target .branch i 2 (signed 8 (byte (i + 1))))
  else if first = 0x0f && 0x80 ≤ byte (i + 1) && byte (i + 1) ≤ 0x8f then
    some (target .branch i 6 (signed 32 (readLE byte (i + 2) 4)))
  else none

def arm (byte : Nat → Nat) (i : Nat) : Option Transfer :=
  let word := readLE byte i 4
  if word = 0xd65f03c0 then some ⟨.return_, i, 0⟩
  else if bits word 26 6 = 37 then some (target .call i 0 (signed 26 (bits word 0 26) * 4))
  else if bits word 26 6 = 5 then some (target .branch i 0 (signed 26 (bits word 0 26) * 4))
  else if bits word 24 8 = 0x54 || bits word 25 6 = 0x1a then
    some (target .branch i 0 (signed 19 (bits word 5 19) * 4))
  else if bits word 25 6 = 0x1b then
    some (target .branch i 0 (signed 14 (bits word 5 14) * 4))
  else none

def rvCompressed (word i : Nat) : Option Transfer :=
  let opcode := bits word 0 2
  let funct := bits word 13 3
  if word = 0x8082 then some ⟨.return_, i, 0⟩
  else if opcode = 1 && funct = 5 then
    let delta := bits word 12 1 * 2048 + bits word 8 1 * 1024 +
      bits word 9 2 * 256 + bits word 6 1 * 128 + bits word 7 1 * 64 +
      bits word 2 1 * 32 + bits word 11 1 * 16 + bits word 3 3 * 2
    some (target .branch i 0 (signed 12 delta))
  else if opcode = 1 && (funct = 6 || funct = 7) then
    let delta := bits word 12 1 * 256 + bits word 5 2 * 64 +
      bits word 2 1 * 32 + bits word 10 2 * 8 + bits word 3 2 * 2
    some (target .branch i 0 (signed 9 delta))
  else none

def rv (byte : Nat → Nat) (i : Nat) : Option Transfer :=
  let half := readLE byte i 2
  if bits half 0 2 ≠ 3 then rvCompressed half i
  else
    let word := readLE byte i 4
    let opcode := bits word 0 7
    if opcode = 0x6f then
      let delta := bits word 31 1 * 1048576 + bits word 12 8 * 4096 +
        bits word 20 1 * 2048 + bits word 21 10 * 2
      let rd := bits word 7 5
      some (target (if rd = 1 then .call else .branch) i 0 (signed 21 delta))
    else if opcode = 0x63 then
      let delta := bits word 31 1 * 4096 + bits word 7 1 * 2048 +
        bits word 25 6 * 32 + bits word 8 4 * 2
      some (target .branch i 0 (signed 13 delta))
    else none

def decode (isa : ISA) (byte : Nat → Nat) (i : Nat) : Option Transfer :=
  match isa with
  | .arm64 => arm byte i
  | .riscv64 => rv byte i
  | .x86_64 => x86 byte i

structure Image where
  isa : ISA
  bytes : Array UInt8
  offsets : List Nat
  branchEdges : List (Nat × Nat)
  returnSite : Nat

def Image.read (image : Image) (i : Nat) : Nat := image.bytes[i]!.toNat

def Image.transfers (image : Image) : List Transfer :=
  image.offsets.filterMap (decode image.isa image.read)

structure CallSite where
  site : Nat
  target : Nat
  bytes : List UInt8
  continuation : List UInt8

structure Profile where
  image : Image
  entry : Nat
  caller : CallSite
  nested : List CallSite

/-- Offsets are the instruction boundaries from the audited disassembly.
The decoder recomputes control-transfer operands at those boundaries. -/
def Profile.controlChecked (p : Profile) : Bool :=
  let actual := p.image.transfers
  let branches := actual.filter (·.kind == .branch)
  let calls := actual.filter (·.kind == .call)
  let returns := actual.filter (·.kind == .return_)
  let expectedBranches := p.image.branchEdges.map fun (site, dst) => Transfer.mk .branch site dst
  let expectedCalls := p.nested.map fun call =>
    Transfer.mk .call (call.site - p.entry) ((call.target : Int) - p.entry)
  branches == expectedBranches && calls == expectedCalls &&
    returns == [⟨.return_, p.image.returnSite, 0⟩] &&
    p.image.branchEdges.all (fun edge => p.image.offsets.contains edge.2)

/-- Validate caller displacement and nested call and continuation bytes. -/
def Profile.bytesChecked (p : Profile) : Bool :=
  let callerByte := fun i => (p.caller.bytes[i]?.getD 0).toNat
  let expectedCaller : Transfer := ⟨.call, 0, (p.entry : Int) - p.caller.site⟩
  decode p.image.isa callerByte 0 == some expectedCaller &&
    p.nested.all fun call =>
      let site := call.site - p.entry
      (List.range call.bytes.length).all (fun i =>
        p.image.bytes[site + i]? == call.bytes[i]?) &&
      (List.range call.continuation.length).all (fun i =>
        p.image.bytes[site + call.bytes.length + i]? == call.continuation[i]?)

end Quic.OnAck.Linked
