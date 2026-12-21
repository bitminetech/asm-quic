import Proofs.QuicOnAckARM64RecordCode

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {k : Pass} {i : Address}

theorem AtRecord.core (h : AtRecord a m slots k i s) (e : Loaded l a) (z : RecordImage a)
    (scan : Scannable a.b m i) :
    RecordAt.ARM64.EqualEntry (a.b.child .recordAt) s := by
  have g := e.geometry
  have inp := g.recordInHit
  have out := g.recordOutHit
  have src := subinside (Geometry.scratchStack _ _) inp
  have al : os.profile.stack = 0 := by cases os <;> rfl
  have align := g.nested_aligned
  change (childSP os.profile a.b).toNat % 16 = _ at align
  have fields : let y := RecordAt.ARM64.inputWords s
                RecordAt.RingLayout y.ringBase y.head y.capacity y.index := by
    rw [h.input e]
    exact scan.layout
  have read (j : Nat) (room : j+8 ≤ 2520) :
      s.mem.canRead (a.b.connection + BitVec.ofNat 64 j) 8 = true :=
    h.frame.read e _ _ (.inl (g.connHit room (by decide)))
  refine ⟨h.child z,h.live,h.pcEq,?_,?_,?_,?_,?_,?_,?_,z.valid,?_,?_,?_,?_,?_,?_,?_,?_,fields⟩
  · rw [h.conn];exact g.recordConn.2
  · rw [h.arg]
    exact g.cellAlign (d := recordInOffset os.profile) (by cases os <;> decide) (by cases os <;> decide)
  · rw [h.out]
    exact g.cellAlign (d := recordInOffset os.profile+8) (by cases os <;> decide) (by cases os <;> decide)
  · rw [h.sp];exact align.trans al
  · rw [h.conn];exact g.recordConn.1
  · rw [h.arg];exact subvalid g.scratch inp
  · rw [h.out];exact subvalid g.scratch out
  · rw [h.conn];exact read 2208 (by decide)
  · rw [h.arg];exact h.frame.read e _ _ (.inr (.inr (.inr src)))
  · rw [h.conn];exact read 2192 (by decide)
  · rw [h.conn];exact read 2200 (by decide)
  · rw [h.out];exact h.frame.write e _ _ (.inr out)
  · rw [h.out,h.conn];exact fun _ hi _ hj => g.outConn hi hj
  · rw [h.out,h.arg];exact fun _ hi _ hj => g.outIndex hi hj
  · rw [h.out]
    intro i hi j hj eq
    have hit := offset_in g.scratch out hi
    rw [eq] at hit
    exact (z.fixed _ (offset_in z.valid
      (show inside (recordText a.b) (a.b.child .recordAt) 48 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hj)).2 hit

theorem AtRecord.entry (h : AtRecord a m slots k i s) (e : Loaded l a) (z : RecordImage a)
    (scan : Scannable a.b m i) :
    RecordAt.ARM64.LoadedEntry (recordOS os)
      (recordLoad (a.calls (k.call.index os.profile))) s := by
  let d := a.calls (k.call.index os.profile)
  have fit := h.core e z scan
  rw [← recordTarget k e] at fit
  obtain ⟨linked,hit,sep⟩ := h.linked e
  have extent := subvalid e.geometry.code hit
  have position : RecordAt.Registered.Position (RecordAt.ARM64.inputWords s) := by
    rw [h.input e];exact scan.position
  have ret : reg s 30 = continuation d :=
    h.link.trans (resume_eq e k.call)
  have out := h.out
  have perm (j : Nat) (ok : j+4 ≤ 8) : s.mem.canExec (d.actualCall + BitVec.ofNat 64 j) 4 = true := by
    have w : RecordAt.Registered.callExtent os.profile = 8 := by cases os <;> rfl
    rw [w] at hit extent
    exact (Quic.StreamAdvance.ARM64.MemoryFrame.executable h.frame _ _).trans
      (e.executable _ _ (subinside hit (inside_offset extent ok (by decide))))
  have call : s.mem.canExec d.actualCall 4 = true := by simpa using perm 0 (by decide)
  have cont := perm 4 (by decide)
  cases os <;> exact ⟨fit,position,ret,linked,extent,call,cont,by rw [out];exact sep⟩

end Quic.OnAck.ARM64
