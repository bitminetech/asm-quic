import Proofs.QuicOnAckX86SpaceEntry
import Proofs.QuicOnAckX86RecordCode

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {k : Pass} {i : Address}

theorem AtRecord.stackSeparate (h : AtRecord a m slots k i s) (e : Loaded l a) :
    ∀ i j, i < 8 → j < 8 →
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rdx + BitVec.ofNat 64 j := by
  rw [h.sp,h.out]
  intro i j hi hj eq
  have g := e.geometry
  have bound := g.below
  have fs := g.fp_nat
  have st : os.profile.stack = 8 := by cases os <;> rfl
  have num : (childSP os.profile a.b).toNat + 8 ≤ 2^64 :=
    subvalid g.scratch (returnHit e)
  have out : (recordOut os.profile a.b).toNat =
      (a.b.fp os.profile).toNat + (recordInOffset os.profile+8) :=
    Quic.HeapAlloc.Registered.offset_nat g.frameValid (w := 8)
      (by change recordInOffset os.profile + 8 + 8 ≤ frame os.profile;cases os <;> decide) (by decide)
  have small : (recordOut os.profile a.b).toNat+8 ≤ 2^64 := subvalid g.scratch g.recordOutHit
  have low : (childSP os.profile a.b).toNat + 8 ≤ (a.b.fp os.profile).toNat := by
    rw [childSP,g.nested_sp,st]
    unfold writable depth at bound
    rw [st] at bound
    omega
  rw [← BitVec.toNat_inj,BitVec.toNat_add,BitVec.toNat_add,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat] at eq
  omega

theorem AtRecord.core (h : AtRecord a m slots k i s) (e : Loaded l a) (z : RecordImage a)
    (scan : Scannable a.b m i) :
    RecordAt.X86_64.EqualEntry s (a.b.child .recordAt) a.readable a.writable a.executable := by
  have g := e.geometry
  have inp := g.recordInHit
  have out := g.recordOutHit
  have src := subinside (Geometry.scratchStack _ _) inp
  have al : os.profile.stack = 8 := by cases os <;> rfl
  have align := g.nested_aligned
  change (childSP os.profile a.b).toNat % 16 = _ at align
  have fields : let y := RecordAt.X86_64.inputWords s
                RecordAt.RingLayout y.ringBase y.head y.capacity y.index := by
    rw [h.input e]
    exact scan.layout
  refine ⟨h.live,h.child z,h.pcEq,?_,?_,?_,?_,?_,h.direction,?_,?_,?_,?_,z.valid,
    ?_,?_,?_,?_,?_,?_,?_,h.stackSeparate e,?_,fields⟩
  · rw [h.link]
    apply (e.executable _ _).2
    apply g.site
    rw [size os]
    cases k <;> decide
  · rw [h.conn];exact g.recordConn.2
  · rw [h.arg]
    exact g.cellAlign (d := recordInOffset os.profile) (by cases os <;> decide) (by cases os <;> decide)
  · rw [h.out]
    exact g.cellAlign (d := recordInOffset os.profile+8) (by cases os <;> decide) (by cases os <;> decide)
  · rw [h.sp];exact align.trans al
  · rw [h.conn];exact g.recordConn.1
  · rw [h.arg];exact subvalid g.scratch inp
  · rw [h.out];exact subvalid g.scratch out
  · rw [h.sp];exact subvalid g.scratch (returnHit e)
  · rw [h.conn]
    exact fun j hj => (e.readable _ (.inl (offset_in g.state g.connRegion (show j < 2520 by omega)))).1
  · rw [h.arg]
    exact fun _ hi => (e.readable _ (.inr (.inr (.inr (offset_in g.stack src hi))))).1
  · rw [h.out]
    exact fun _ hi => (e.writable _ (.inr (offset_in g.scratch out hi))).1
  · rw [h.sp]
    exact fun _ hi => (e.readable _ (.inr (.inr (.inr
      (offset_in g.stack (subinside (Geometry.scratchStack _ _) (returnHit e)) hi))))).1
  · exact fun _ hi => (z.executable _ (offset_in z.valid
      (show inside (recordText a.b) (a.b.child .recordAt) 41 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi)).1
  · rw [h.conn,h.out];exact fun _ _ hi hj => Ne.symm (g.outConn hj hi)
  · rw [h.arg,h.out];exact fun _ _ hi hj => Ne.symm (g.outIndex hj hi)
  · rw [h.out]
    intro i j hi hj eq
    have hit := offset_in z.valid
      (show inside (recordText a.b) (a.b.child .recordAt) 41 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi
    rw [eq] at hit
    exact (z.fixed _ hit).2 (offset_in g.scratch out hj)

theorem AtRecord.entry (h : AtRecord a m slots k i s) (e : Loaded l a) (z : RecordImage a)
    (scan : Scannable a.b m i) :
    Nonempty (RecordAt.X86_64.LoadedEntry (recordOS os)
      (recordLoad (a.calls (k.call.index os.profile))) s) := by
  let d := a.calls (k.call.index os.profile)
  have fit := h.core e z scan
  rw [← recordTarget k e] at fit
  obtain ⟨linked,hit,sep⟩ := h.linked e
  have extent := subvalid e.geometry.code hit
  have position : RecordAt.Registered.Position (RecordAt.X86_64.inputWords s) := by
    rw [h.input e];exact scan.position
  have ret : s.mem.readSize .q s.regs.rsp = continuation d :=
    h.link.trans (resume_eq e k.call)
  have out := h.out
  have perm : ∀ j < RecordAt.Registered.callExtent os.profile,
      a.executable (d.actualCall + BitVec.ofNat 64 j) :=
    fun j hj => (e.executable _ (offset_in e.geometry.code hit hj)).1
  cases os <;> exact ⟨⟨a.readable,a.writable,a.executable,fit,position,ret,linked,extent,perm,
    by rw [out];exact sep⟩⟩

end Quic.OnAck.X86_64
