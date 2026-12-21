import Proofs.QuicOnAckARM64HistoryProbeGuard

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

namespace HistoryProbe

variable {v : Held} {i : Nat} {row : Range}

def readPairLog (b : Buffers) (i : Nat) : List Event :=
  [⟨b.entry+232,4,[]⟩,
   ⟨b.entry+236,4,[(.read,pair b i,16)]⟩,
   ⟨b.entry+240,4,[]⟩]

theorem readPairScope (e : Loaded l a) (data : PairData a.b m i row) : Scoped os.profile a.b (readPairLog a.b i) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 232)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 236)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,pair a.b i,16)) (.inr (.inr (.inl (data.span g)))))) ?_
  refine Scoped.cons (g.observed (d := 240)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem readPair (e : Loaded l a) (h : Cursor a q m v s 232 i)
    (data : PairData a.b m i row) :
    ∃ t, Path engine os.profile a.b (readPairLog a.b i) s t ∧
      Cursor a q m v t 244 (i+1) ∧
      (reg t 15).toNat = row.smallest ∧ (reg t 16).toNat = row.largest := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+232 := act.pc
  have r0 := at_inst232 (s := u0) e act.frame act.live p0
  let u1 := inst232 u0
  change Path engine os.profile a.b [⟨a.b.entry+232,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+236 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have loc : reg u1 14 = pair a.b i := by
    change reg s 21 + (reg s 13 <<< 4) = _
    rw [h.index,act.ranges,pairShift];rfl
  have r1 := at_inst236 (s := u1) e act.frame act.live p1
    (act.frame.read e _ _ (by rw [loc];exact .inr (.inr (.inl (data.left g)))))
    (act.frame.read e _ _ (by erw [loc,BitVec.add_zero];exact .inr (.inr (.inl (data.right g)))))
  let u2 := inst236 u1
  change Path engine os.profile a.b [⟨a.b.entry+236,4,[(.read,reg u1 14,16)]⟩] u1 u2 at r1
  rw [loc] at r1
  have p2 : u2.pc = a.b.entry+240 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst240 (s := u2) e act.frame act.live p2
  let u3 := inst240 u2
  change Path engine os.profile a.b [⟨a.b.entry+240,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+244 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have low : (u1.mem.read64 (reg u1 14)).toNat = row.smallest := by
    erw [loc,read_word _ _ (subvalid g.pairs (data.left g))]
    change (wordAt (bytes s.mem) (pair a.b i)).toNat = _
    rw [h.mem,data.low]
  have high : (u1.mem.read64 (reg u1 14+0+8)).toNat = row.largest := by
    erw [loc,BitVec.add_zero,read_word _ _ (subvalid g.pairs (data.right g))]
    change (wordAt (bytes s.mem) (pair a.b i+8)).toNat = _
    rw [h.mem,data.high]
  have idx : reg u3 13 = BitVec.ofNat 64 (i+1) := by
    change reg s 13+1 = _
    rw [h.index,BitVec.ofNat_add];rfl
  exact ⟨u3,r0.append (r1.append (r2)),⟨⟨act.frame,p3,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.mem,h.pn,h.ptr,h.progress,h.info,h.flags,h.selected,idx⟩,low,high⟩

end HistoryProbe
end Quic.OnAck.ARM64
