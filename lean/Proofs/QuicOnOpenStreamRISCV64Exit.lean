import Proofs.QuicOnOpenStreamRISCV64System
import Proofs.QuicOnOpenStreamPreserved

noncomputable section
namespace Quic.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.HeapAlloc.Registered (offset_nat offset_in)

theorem saved_position (e : Loaded load a) (j : Nat) (hj : j < (saved a).length) :
    (saveBase a.b + BitVec.ofNat 64 (8*j)).toNat =
      (a.b.fp .linuxRV).toNat + (0+8*j) := by
  change (saveBase (buffers a) + BitVec.ofNat 64 (8*j)).toNat = _
  rw [save_position a]
  change j < 10 at hj
  apply offset_nat e.geometry.frameValid (w := 8) _ (by decide)
  change _ ≤ Registered.frame .linuxRV
  have sz : Registered.frame .linuxRV = 160 := by rfl
  omega

theorem spill_after (e : Loaded load a) (k : LookupReady a s)
    (u : Unchanged .linuxRV a.b (bytes a s) (bytes a t)) :
    Spill (saveBase a.b) (saved a) (bytes a t) := by
  intro j hj
  have pos := saved_position e j hj
  have cell := save_cell e j hj
  have req := e.geometry.request.2.1
  have q : requestAt .linuxRV = 80 := by rfl
  have limit : j < 10 := hj
  exact (u.word e.geometry cell.fit (by unfold buffers; omega)
    (by unfold buffers; omega)).trans (k.held.spill j hj)


theorem byte_address (a : Invocation) (s : RAMMachine) (v : Address) :
    bytes a s v.toNat = UInt8.ofBitVec (mappedRead a.physical s v) := by
  simp [bytes,mappedBytesView,v.isLt]

theorem byte_in_word {loc v : Address} (hit : (Region.mk loc 8).Contains v) :
    ∃ i < 8, loc + BitVec.ofNat 64 i = v := by
  unfold Region.Contains at hit
  dsimp only at hit
  refine ⟨v.toNat-loc.toNat,by omega,?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : v.toNat - loc.toNat < 2^64),
    Nat.add_sub_of_le hit.1,Nat.mod_eq_of_lt v.isLt]

theorem lookup_distinct (e : Loaded load a) (k : LookupReady a s)
    {v q : Address} (hit : changed .linuxRV a.b v) (eq : a.physical v = a.physical q) :
    v = q := by
  let d : Lookup.RVBody.Call .connection := ⟨guest e k,lookup_platform e k⟩
  have fromWord (loc : Address) (can : Lookup.RVBody.canWrite d.g.d.b loc)
      (mem : (Region.mk loc 8).Contains v) : v = q := by
    obtain ⟨i,hi,rfl⟩ := byte_in_word mem
    exact d.grants.writeInjective _ can q i hi eq
  rcases hit with dst|stack
  · exact fromWord _ (Lookup.RVBody.dst d) dst
  · change (Region.mk d.g.d.b.low 16).Contains v at stack
    unfold Region.Contains at stack
    dsimp only at stack
    by_cases short : v.toNat < d.g.d.b.low.toNat + 8
    · exact fromWord _ (Lookup.RVBody.low d).1 ⟨stack.1,short⟩
    · apply fromWord _ (Lookup.RVBody.high d).1
      have fit : d.g.d.b.low.toNat + 16 < 2^64 := d.g.d.valid.sp
      have eq : (Lookup.atByte d.g.d.b.low 8).toNat = d.g.d.b.low.toNat + 8 :=
        offset_nat (r := ⟨d.g.d.b.low,16⟩) (d := 8) (w := 8) (by exact Nat.le_of_lt fit)
          (by change 8+8 ≤ 16;decide) (by decide)
      change (Lookup.atByte d.g.d.b.low 8).toNat ≤ v.toNat ∧
        v.toNat < (Lookup.atByte d.g.d.b.low 8).toNat+8
      omega

structure LookupExit (a : Invocation) (s t : RAMMachine) : Prop where
  frame : Framed a t
  unchanged : Unchanged .linuxRV a.b (bytes a s) (bytes a t)
  offset : wordAt (bytes a t) (a.b.request .linuxRV) = a.x.offset
  pc : t.regs.get? .PC = some (address (buffers a).entry 40)
  regs : ∀ i, ¬ Quic.Lookup.RVBody.scratch i → t.regs.get? i = s.regs.get? i

def connection (e : Loaded load a) (k : LookupReady a s) : Lookup.RVBody.Call .connection :=
  ⟨guest e k,lookup_platform e k⟩

theorem lookup_exit (e : Loaded load a) (k : LookupReady a s) {es}
    (w : Lookup.Witness (Lookup.RVBody.model .connection) (connection e k) t es) :
    LookupExit a s t := by
  have keep := System.kept _ w
  have abi : Lookup.RVBody.ABI (connection e k) t := w.abi
  have frame : Lookup.RVBody.Frame (connection e k) t := w.frame
  have f := k.held.frame.1
  have call : CallFrame a t := by
    refine ⟨?_,fun i hi => (f.ram i hi).trans (keep.2 i (.inl hi)),
      fun i hi => keep.1 i (f.retains i hi)⟩
    intro r hr
    refine (f.regs r hr).trans (abi.2 r ?_).symm
    intro bad
    apply hr
    simp [Lookup.RVBody.scratch] at bad
    rcases bad with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [duringCall,StreamNew.RISCV64.volatileReg,ScratchRegister]
  have same : Unchanged .linuxRV a.b (bytes a s) (bytes a t) := by
    intro v hv
    rw [byte_address,byte_address]
    unfold mappedRead
    rw [frame (a.physical v).toNat]
    · rfl
    intro q hit eq
    have alias := lookup_distinct e k (v := q) (q := v) hit (BitVec.eq_of_toNat_eq eq.symm)
    exact hv (alias ▸ (show changed .linuxRV a.b q from hit))
  have fr : Framed a t := by
    refine ⟨call,fun v away => Eq.trans (same v ?_) (k.held.frame.2 v away)⟩
    exact fun hit => away.2.2 (e.geometry.changed_scratch hit)
  refine ⟨fr,same,?_,abi.1,abi.2⟩
  apply wordBytes (subvalid e.geometry.scratch e.geometry.outputFit)
  intro i hi
  have result : t.mem[(a.physical (a.b.request .linuxRV + BitVec.ofNat 64 i)).toNat]? =
      some ((((connection e k).g.d.v.answer) >>> (8 * i)).setWidth 8) := w.result.2 i hi
  have dv : Slot.Registered.Agrees (lookupValues a.x) (connection e k).g.d.v :=
    lookup_header e k.held.view
  rw [← dv.answer] at result
  rw [byte_address,mappedRead,result]
  rfl

end Quic.OnOpenStream.RISCV64
