import Expected.QuicConnFindODCIDInputs
import Expected.QuicConnFindODCIDImages

namespace Quic.ConnFindODCID.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile Load Event Timing Fits LoadPreserved)

structure Public where
  entry : Word
  buffers : Buffers
  stack : Word
  continuation : Word
  path : Path

structure SiteOffsets where
  capBranch : Nat
  start : Nat
  short : Nat
  miss : Nat
  store : Nat
  advance : Nat
  checked : List Nat

def sites : Profile → SiteOffsets
  | .linuxX86 | .macosX86 | .windowsX86 =>
      ⟨4, 43, 186, 192, 195, 171, [57,64,71,77,86,99,112,125,134,144,154,164,169]⟩
  | .linuxArm | .macosArm | .windowsArm =>
      ⟨8, 40, 228, 236, 240, 216, [48,56,68,80,92,108,124,140,156,172,188,204,212]⟩
  | .linuxRV =>
      ⟨8, 48, 200, 208, 212, 188, [56,64,76,84,92,104,116,128,140,152,164,176,184]⟩

def Check.ordinal : Check → Nat
  | .unused => 0 | .client => 1 | .state => 2 | .socket => 3 | .length => 4
  | .id0 => 5 | .id1 => 6 | .id2 => 7 | .address0 => 8 | .address1 => 9
  | .address2 => 10 | .address3 => 11 | .hit => 12

def instructionWidths (p : Profile) : List (Nat × Nat) :=
  (offsets p).zip (((offsets p).drop 1 ++ [(image p).length]).zipWith (· - ·) (offsets p))

def span (p : Profile) (a b : Nat) : List (Nat × Nat) :=
  (instructionWidths p).filter fun (off, _) => a ≤ off && off ≤ b

def advance (p : Profile) : List (Nat × Nat) :=
  let s := sites p
  span p s.advance (s.short - 1)

def scanned (p : Profile) : List Check → List (Nat × Nat)
  | [] => span p (sites p).start (if p.stack = 8 then 46 else (sites p).start)
  | c :: cs =>
      let s := sites p
      span p s.start (s.checked[c.ordinal]?.getD s.start) ++
        if c = .hit then [] else advance p ++ scanned p cs

def pathInstructions (p : Profile) (path : Path) : List (Nat × Nat) :=
  let s := sites p
  match path with
  | .tooSmall => span p 0 s.capBranch ++ span p s.short (s.miss - 1)
  | .malformed => span p 0 (if p.stack = 8 then 17 else 20) ++ span p s.miss (image p).length
  | .lookup visits =>
      span p 0 (s.start - 1) ++ scanned p visits ++
        span p (if visits.getLast? = some .hit then s.store else s.miss) (image p).length

def slotEvents (b : Buffers) (i : Nat) (c : Check) : List Event :=
  let a := slotAddress b ConnAt.tableOffset i
  ([[⟨.read,a + 4,4⟩], [⟨.read,a + 16,8⟩], [⟨.read,a + 8,8⟩],
    [⟨.read,a + 32,8⟩], [⟨.read,a + 232,8⟩],
    [⟨.read,b.cid + 8,8⟩, ⟨.read,a + 240,8⟩],
    [⟨.read,b.cid + 16,8⟩, ⟨.read,a + 248,8⟩],
    [⟨.read,b.cid + 24,8⟩, ⟨.read,a + 256,8⟩],
    [⟨.read,b.address,8⟩, ⟨.read,a + 40,8⟩],
    [⟨.read,b.address + 8,8⟩, ⟨.read,a + 48,8⟩],
    [⟨.read,b.address + 16,8⟩, ⟨.read,a + 56,8⟩],
    [⟨.read,b.address + 24,8⟩, ⟨.read,a + 64,8⟩]].take (c.ordinal + 1)).flatten

def dataEvents (p : Profile) (k : Public) : List Event :=
  let b := k.buffers
  let ret := if p.stack = 8 then [⟨.read,k.stack,8⟩] else []
  let capacity := [⟨.read,b.capacity,8⟩]
  let length := [⟨.read,b.cid,8⟩]
  let store := [⟨.write,b.output,8⟩]
  match k.path with
  | .tooSmall => capacity ++ ret
  | .malformed => capacity ++ length ++ store ++ ret
  | .lookup checks => capacity ++ length ++
      [⟨.read,b.node + 920,8⟩, ⟨.read,b.node + 912,8⟩, ⟨.read,b.socket,8⟩] ++
      checks.zipIdx.flatMap (fun (c,i) => slotEvents b i c) ++ store ++ ret

structure Trace where
  fetches : List Event
  data : List Event
  deriving DecidableEq

def trace (p : Profile) (k : Public) : Trace :=
  ⟨(pathInstructions p k.path).map fun (off,width) =>
      ⟨.fetch,k.entry + BitVec.ofNat 64 off,width⟩, dataEvents p k⟩

def duration (timing : Timing) (env : timing.Environment) (t : Trace) : Nat :=
  t.fetches.length * timing.retireCost env +
    ((t.fetches ++ t.data).map (timing.cost env)).sum

def Footprint (p : Profile) (k : Public) (extent : Extents) (t : Trace) : Prop :=
  (∀ e ∈ t.fetches, e.kind = .fetch ∧ Fits ⟨k.entry,(image p).length⟩ e) ∧
  ∀ e ∈ t.data, match e.kind with
    | .read => (∃ region ∈ k.buffers.inputRegions extent, Fits region e) ∨
        Fits ⟨k.stack,p.stack⟩ e
    | .write => Fits k.buffers.outputRegion e
    | .fetch => False

def Linked (p : Profile) (load : Load p) (byte : Word → BitVec 8)
    (exec : Word → Nat → Prop) : Prop :=
  let site := inbound p
  let successor := load.actualCall + BitVec.ofNat 64 site.opcode.length
  let setup := load.actualCall - BitVec.ofNat 64 site.setup.length
  load.linkedEntry = site.entry ∧ load.linkedCall = site.call ∧
  exec setup site.setup.length ∧ exec load.actualCall site.opcode.length ∧
  exec successor site.successors.length ∧
  (∀ i : Fin site.setup.length, byte (setup + BitVec.ofNat 64 i.val) = site.setup[i.val].toBitVec) ∧
  (∀ i : Fin site.opcode.length,
    byte (load.actualCall + BitVec.ofNat 64 i.val) = site.opcode[i.val].toBitVec) ∧
  ∀ i : Fin site.successors.length,
    byte (successor + BitVec.ofNat 64 i.val) = site.successors[i.val].toBitVec

end Quic.ConnFindODCID.Registered
