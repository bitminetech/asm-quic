import Expected.QuicRefLostLossLink
import Proofs.QuicRefLostTransfer
import Proofs.QuicRefLostBinding

namespace Quic.RefLost.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.StreamLost.Linked (entry childPC sites Incoming text)
open Quic.StreamLoss.Registered (Loan calleeSize Holds frameSize stackLimit)

set_option maxHeartbeats 3600000
set_option maxRecDepth 24000

variable {pr : Profile} {l : Load pr} {d : Children l} {p : Buffers}
variable {z : LossLink d} {orig m : Bytes} {off : Address} {w : Loan}
variable {q : StreamLost.Request} {a : Input orig p}

theorem streamFacts (pr : Profile) :
    (linkMap pr).entry + BitVec.ofNat 64 (Site.stream.target pr) = entry pr ∧
    (Site.stream.edge pr).site = BitVec.ofNat 64 (streamSite pr).pc ∧
    streamSite pr ∈ sites pr ∧ partOf pr (streamBlock pr) = true := by
  cases pr <;> exact ⟨rfl,rfl,List.mem_cons_self,by decide +kernel⟩

theorem Bound.streamSetup (b : Bound d p) (z : LossLink d) (off : Address) :
    let r := (streamBuffers z p off).entryText pr (streamSite pr)
    r.base = (streamBlock pr).1 + (d.load .stream).slide ∧
    r.Valid ∧ ∀ v, r.Contains v → (p.code pr).Contains v := by
  have fact := streamFacts pr
  let op := streamBlock pr
  have ok : partOf pr op = true := fact.2.2.2
  have pos : (streamBuffers z p off).ret - BitVec.ofNat 64 pr.callLength -
      BitVec.ofNat 64 (streamSite pr).prefixBytes.length = op.1 + (d.load .stream).slide := by
    change continuation (d.load .stream) - _ - _ = _
    rw [continuation,(d.load _).callIdentity,d.call,fact.2.1]
    unfold op streamBlock
    dsimp only
    bv_omega
  refine ⟨pos,?_⟩
  let i := (op.1 - (linkMap pr).entry).toNat
  have eq : op.1 + (d.load .stream).slide = p.entry + BitVec.ofNat 64 i := by
    rw [d.shared,b.base,l.entryIdentity,b.entry]
    unfold i
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
    bv_omega
  unfold partOf at ok
  obtain ⟨nonempty,fit,_⟩ := of_decide_eq_true ok
  have loc : (p.entry + BitVec.ofNat 64 i).toNat = p.entry.toNat+i := offset_nat b.valid fit nonempty
  have hi : p.entry.toNat+(image pr).length ≤ 2^64 := b.valid
  have bound : i+op.2.length ≤ (image pr).length := fit
  change (Region.mk _ op.2.length).Valid ∧ ∀ v, (Region.mk _ op.2.length).Contains v → _
  simp only [Region.Valid,Region.Contains,Buffers.code,pos,eq,loc]
  constructor
  · omega
  · intro v hv;omega

namespace Geometry
variable (g : Geometry pr p)
include g

theorem child_space : frameSize pr ≤ (p.childSP pr).toNat := by
  have h := g.child_nat
  have b := g.frame_nat
  have f := g.space
  have cap : pr.stack ≤ stackLimit pr := by cases pr <;> decide
  unfold totalSize at f
  unfold frameSize
  omega

theorem child_bottom (z : LossLink d) (off : Address) :
    ((streamBuffers z p off).stack pr).base.toNat = (p.stackWrite pr).base.toNat := by
  let n := frameSize pr
  have ok : n ≤ (p.childSP pr).toNat := g.child_space
  have eq : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ok (p.childSP pr).isLt)]
  change (p.childSP pr - BitVec.ofNat 64 n).toNat = _
  rw [BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 n).toNat ≤ (p.childSP pr).toNat; rwa [eq]),eq,g.stack_nat]
  have h := g.child_nat
  have b := g.frame_nat
  have cap : pr.stack ≤ stackLimit pr := by cases pr <;> decide
  unfold totalSize
  unfold n frameSize
  omega

theorem child_top (z : LossLink d) (off : Address) :
    ((streamBuffers z p off).stack pr).base.toNat + stackLimit pr = (p.frameBase pr).toNat := by
  rw [g.child_bottom,g.stack_nat,g.frame_nat]
  have f := g.space
  unfold totalSize at *
  omega

theorem child_stack {v : Address} (h : ((streamBuffers z p off).stack pr).Contains v) :
    (p.stackWrite pr).Contains v := by
  obtain ⟨lo,hi⟩ := h
  rw [g.child_bottom] at lo hi
  exact ⟨lo,Nat.lt_of_lt_of_le hi (Nat.add_le_add_left (Nat.le_add_left _ _) _)⟩

theorem arg_stack {v : Address} (h : (Region.mk (p.arg pr) 24).Contains v) :
    (p.stackWrite pr).Contains v :=
  ⟨Nat.le_trans g.arg_area.1 h.1,Nat.lt_of_lt_of_le h.2
    (Nat.le_trans (Nat.add_le_add_left (by decide : 24 ≤ 32) _) g.arg_area.2)⟩

end Geometry

namespace Transfer
variable (x : Transfer pr a q m off) (g : Geometry pr p)
include x g

theorem slot : (p.state+off).toNat = p.state.toNat+off.toNat := by
  have h : p.state.toNat+p.extent ≤ 2^64 := g.stateValid
  have f := x.fit
  rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]

theorem slot_inside : inside p.ram (p.state+off) 352 := by
  simpa using inside_offset g.stateValid x.fit (by decide : 0 < 352)

theorem slot_contains {v : Address} (h : (Region.mk (p.state+off) 352).Contains v) :
    p.ram.Contains v :=
  ⟨Nat.le_trans (x.slot_inside g).1 h.1,Nat.lt_of_lt_of_le h.2 (x.slot_inside g).2⟩

end Transfer
end Quic.RefLost.Registered
