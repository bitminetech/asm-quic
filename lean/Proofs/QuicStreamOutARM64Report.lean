import Proofs.QuicStreamOutReport
import Proofs.QuicStreamOutARM64Epilogue
import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64ReportSites

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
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
variable {ring : Load os.profile}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

theorem savedBounds (a : Invocation os) :
    ∀ d v, (d,v) ∈ saved a.initial → d + 8 ≤ frame os.profile := by
  intro d v hit
  simp only [saved,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
  have fs : frame os.profile = 192 := by cases os <;> rfl
  rw [fs]
  rcases hit with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide

def reportLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1216,4,[(.read,cell p b 80,8)]⟩,
   ⟨b.entry+1220,4,[]⟩,
   ⟨b.entry+1224,4,[(.write,b.report,8)]⟩,
   ⟨b.entry+1228,4,[]⟩]

theorem reportScope (e : Loaded l a) : Scoped os.profile a.b (reportLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1216)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.read,cell os.profile a.b 80,8))
      (show reads os.profile a.b (cell os.profile a.b 80) 8 from
        .inr (.inr (.inr (g.frameRead (d := 80) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 1220)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1224)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.write,a.b.report,8))
      (reportWrite os.profile a.b))) ?_
  refine Scoped.cons (g.observed (d := 1228)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem reportExit {n : Nat} (e : Loaded l a) (c : Children Arm64.State)
    (h : Active a s 1216 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a)) :
    ∃ t, Route engine os.profile a.b c ((reportLog os.profile a.b).map Observation.step) s t ∧
      Ready a t ∧ reg t 0 = 0 ∧ bytes t.mem = reported a.b (bytes s.mem) n := by
  have g := e.geometry
  have slots : Saved os.profile a.b (bytes s.mem) (saved a.initial) :=
    ⟨bank.drop.value⟩
  have p0 : s.pc = a.b.entry+1216 := h.pc
  let u := inst1216 s
  have slot0 : (80,a.b.cursor) ∈ dataSlots a := by simp [dataSlots,controlSlots]
  have loc0 : s.sp+80 = cell os.profile a.b 80 := by
    change s.sp+80 = _
    rw [h.sp];rfl
  have read0 : s.mem.read64 (s.sp+80) = a.b.cursor := by
    rw [loc0,Quic.TPWrite.ARM64.read_word _ _ (bank.cellValid g slot0)]
    exact bank.value _ _ slot0
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  have r0 := at_inst1216 (s := s) e h.frame h.live p0 al
    (h.frame.read e _ _ (by rw [loc0];exact bank.cellRead g slot0))
  change Path engine os.profile a.b [⟨a.b.entry+1216,4,[(.read,s.sp+80,8)]⟩] s u at r0
  rw [loc0] at r0
  have p1 : u.pc = a.b.entry+1220 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let v := inst1220 u
  have r1 := at_inst1220 (s := u) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+1220,4,[]⟩] u v at r1
  have p2 : v.pc = a.b.entry+1224 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let w := inst1224 v
  have ptr : reg v 28 = a.b.report := h.report
  have diff : reg v 9 = BitVec.ofNat 64 n := by
    change reg s 21 - s.mem.read64 (s.sp+80) = _
    rw [h.cursor,read0,cursorDiff]
  have r2 := at_inst1224 (s := v) e h.frame h.live p2
    (h.frame.write e _ _ (by rw [ptr];exact reportWrite _ _))
  change Path engine os.profile a.b [⟨a.b.entry+1224,4,[(.write,reg v 28,8)]⟩] v w at r2
  rw [ptr] at r2
  obtain ⟨frame,stored⟩ := store_at (s := v) (t := w) (w := BitVec.ofNat 64 n) e h.frame
    (reportWrite _ _) (by rw [← ptr,← diff];rfl)
  have p3 : w.pc = a.b.entry+1228 := by
    change v.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let t := inst1228 w
  have r3 := at_inst1228 (s := w) e frame h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+1228,4,[]⟩] w t at r3
  have p4 : t.pc = a.b.entry+1232 := by
    change w.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (reportLog os.profile a.b) s t :=
    r0.append (r1.append (r2.append r3))
  have eq : bytes t.mem = reported a.b (bytes s.mem) n := stored
  exact ⟨t,.block path (reportScope e),⟨frame,h.live,p4,h.sp,⟨h.vectors,h.platform⟩,
    slots.report g (savedBounds a) eq⟩,rfl,eq⟩

end Quic.StreamOut.ARM64
