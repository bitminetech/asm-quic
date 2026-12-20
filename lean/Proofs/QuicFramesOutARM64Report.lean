import Proofs.QuicFramesOutReport
import Proofs.QuicFramesOutARM64ReportSites
import Proofs.QuicFramesOutARM64Active

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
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

theorem savedBounds (a : Invocation os) :
    ∀ d v, (d,v) ∈ saved a.initial → d + 8 ≤ frame os.profile := by
  intro d v hit
  simp only [saved,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
  have fs : frame os.profile = 224 := by cases os <;> rfl
  rw [fs]
  rcases hit with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide

def reportLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1160,4,[]⟩,
   ⟨b.entry+1164,4,[(.write,b.report,8)]⟩,
   ⟨b.entry+1168,4,[]⟩]

theorem reportScope (e : Loaded l a) : Scoped os.profile a.b (reportLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1160)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1164)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.write,a.b.report,8))
      (reportWrite os.profile a.b))) ?_
  refine Scoped.cons (g.observed (d := 1168)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem reportExit {n : Nat} (e : Loaded l a) (c : Children Arm64.State)
    (h : Active a s 1160 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a)) :
    ∃ t, Route engine os.profile a.b c ((reportLog os.profile a.b).map Observation.step) s t ∧
      Ready a t ∧ reg t 0 = 0 ∧ bytes t.mem = reported a.b (bytes s.mem) n := by
  have g := e.geometry
  have slots : Saved os.profile a.b (bytes s.mem) (saved a.initial) :=
    ⟨bank.value⟩
  let u := s
  have p1 : u.pc = a.b.entry+1160 := h.pc
  let v := inst1160 u
  have r1 := at_inst1160 (s := u) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+1160,4,[]⟩] u v at r1
  have p2 : v.pc = a.b.entry+1164 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let w := inst1164 v
  have ptr : reg v 25 = a.b.report := h.report
  have diff : reg v 9 = BitVec.ofNat 64 n := by
    change reg s 21 - reg s 24 = _
    rw [h.cursor,h.start,cursorDiff]
  have r2 := at_inst1164 (s := v) e h.frame h.live p2
    (h.frame.write e _ _ (by rw [ptr];exact reportWrite _ _))
  change Path engine os.profile a.b [⟨a.b.entry+1164,4,[(.write,reg v 25,8)]⟩] v w at r2
  rw [ptr] at r2
  obtain ⟨frame,stored⟩ := store_at (s := v) (t := w) (w := BitVec.ofNat 64 n) e h.frame
    (reportWrite _ _) (by rw [← ptr,← diff];rfl)
  have p3 : w.pc = a.b.entry+1168 := by
    change v.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let t := inst1168 w
  have r3 := at_inst1168 (s := w) e frame h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+1168,4,[]⟩] w t at r3
  have p4 : t.pc = a.b.entry+1172 := by
    change w.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (reportLog os.profile a.b) s t :=
    r1.append (r2.append r3)
  have eq : bytes t.mem = reported a.b (bytes s.mem) n := stored
  exact ⟨t,.block path (reportScope e),⟨frame,h.live,p4,h.sp,⟨h.vectors,h.platform⟩,
    slots.report g (savedBounds a) eq⟩,rfl,eq⟩

end Quic.FramesOut.ARM64
