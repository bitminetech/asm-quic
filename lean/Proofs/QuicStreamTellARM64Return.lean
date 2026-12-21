import Proofs.QuicStreamTellARM64CommitSites
import Proofs.QuicStreamTellOutput

namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Quic.StreamFree.Registered (written wordAt)

def publishLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1068,4,[(.write,b.freed,8)]⟩,
   ⟨b.entry+1072,4,[]⟩]

theorem publishScope (e : Loaded l a) : Scoped os.profile a.b (publishLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1068)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.freed,8)) (g.outputWrite))) ?_
  refine Scoped.cons (g.observed (d := 1072)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

structure AtReturn (a : Invocation os) (s : Arm64.State) (w : Address) : Prop where
  frame : Framed a s
  live : s.status = .Running
  pc : s.pc = a.b.entry + 1068
  sp : s.sp = a.b.fp os.profile
  ambient : s.vregs = a.initial.vregs ∧ reg s 18 = reg a.initial 18
  dest : reg s 26 = a.b.freed
  value : reg s 0 = w
  bank : Saved os.profile a.b (bytes s.mem) (saved a.initial)

theorem throughReturn {s : Arm64.State} {w : Address} (e : Loaded l a)
    (h : AtReturn a s w) (rest : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b rest
        (((publishLog os.profile a.b) ++ restoreLog os.profile a.b).map Observation.step) s t ∧
      restores a t ∧ reg t 0 = 0 ∧ bytes t.mem = written (bytes s.mem) a.b.freed w := by
  have g := e.geometry
  have savedAfter := h.bank.publish g w (by
    intro i x hi
    simp [saved] at hi
    have fs : frame os.profile = 160 := by cases os <;> rfl
    rw [fs]
    rcases hi with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide)
  let u := inst1068 s
  have r0 := at_inst1068 e h.frame h.live h.pc
    (h.frame.write e _ _ (by rw [h.dest]; exact g.outputWrite))
  change Path engine os.profile a.b [⟨a.b.entry+1068,4,[(.write,reg s 26,8)]⟩] s u at r0
  rw [h.dest] at r0
  obtain ⟨f,m⟩ := store_at (s := s) (t := u) (w := w) e h.frame g.outputWrite
    (by rw [← h.dest,← h.value];rfl)
  have p1 : u.pc = a.b.entry + 1072 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  let z := inst1072 u
  have r1 := at_inst1072 e f h.live p1
  have path : Path engine os.profile a.b (publishLog os.profile a.b) s z := r0.append r1
  have pc : z.pc = a.b.entry + 1076 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have ready : Ready a z :=
    ⟨f,h.live,pc,h.sp,h.ambient,by change Saved _ _ (bytes u.mem) _;rw [m];exact savedAfter⟩
  have code : reg z 0 = 0 := rfl
  obtain ⟨t,back,regs,out,mem⟩ := epilogue e ready rest code
  rw [List.map_append]
  refine ⟨t,.append (.block path (publishScope e)) back,regs,out,?_⟩
  rw [mem]
  exact m

end Quic.StreamTell.ARM64
