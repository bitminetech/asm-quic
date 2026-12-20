import Proofs.QuicOnEEARM64CopyRound

namespace Quic.OnEE.ARM64
open Quic.Baseline Quic.OnEE.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.TPRead (Wire)
variable {q : Pending} {mark cur : Address} {payload xs : Wire}

def copyLog (b : Buffers) (cur : Address) : Nat → List Event
  | 0 => []
  | i+1 => copyLog b cur i ++ roundLog b cur i

theorem copyPrefix (e : Loaded l a) (c : Children Arm64.State)
    (h : CopyAt a s cur payload xs q mark 0) (n : Nat) (hn : n ≤ 9) :
    ∃ t, Route engine os.profile a.b c ((copyLog a.b cur n).map Observation.step) s t ∧
      CopyAt a t cur payload xs q mark n := by
  induction n with
  | zero => exact ⟨s,.block (.nil _) Scoped.empty,h⟩
  | succ i ih =>
    obtain ⟨u,pre,state⟩ := ih (by omega)
    obtain ⟨t,step,next⟩ := copyRound e c state hn
    rw [copyLog,List.map_append]
    exact ⟨_,pre.append step,next⟩

def copyExitLog (b : Buffers) : List Event :=
  [⟨b.entry+376,4,[]⟩]

theorem copyExitScope (e : Loaded l a) : Scoped os.profile a.b (copyExitLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 376)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

structure Staged (a : Invocation os) (s : Arm64.State) (cur : Address) (payload xs : Wire)
    (q : Pending) (mark : Address) : Prop where
  stage : Staging a s 396 cur payload xs q mark 9
  base : reg s 10 = a.b.tls

theorem exitCopy (e : Loaded l a) (c : Children Arm64.State)
    (h : CopyAt a s cur payload xs q mark 9) :
    ∃ t, Route engine os.profile a.b c ((copyExitLog a.b).map Observation.step) s t ∧
      Staged a t cur payload xs q mark := by
  have st := h.stage
  have g := st.loop.scan
  have f := g.exit
  have zero : reg s 9 = 0 := h.left
  have p0 : s.pc = a.b.entry+376 := f.pc
  let t := {s with pc := s.pc+20}
  have path : Path engine os.profile a.b (copyExitLog a.b) s t := by
    have step := at_inst376 e f.frame f.live p0
    rw [inst376,if_pos zero] at step
    exact step
  have pc : t.pc = a.b.entry + 396 := by
    change s.pc+20 = _
    rw [p0,BitVec.add_assoc];rfl
  exact ⟨t,.block path (copyExitScope e),⟨⟨⟨⟨f.frame,f.live,pc,f.sp,f.ambient,f.bank⟩,
    g.outside,g.deferred,g.conn,g.limit,g.work,g.flags,g.params⟩,st.loop.input,st.loop.cursor⟩,
    st.input,st.size,st.count,st.copied⟩,h.base⟩

def scratchLog (p : Profile) (b : Buffers) (cur : Address) :=
  stageALPNLog p b ++ copyLog b cur 9 ++ copyExitLog b

theorem copyALPN (e : Loaded l a) (c : Children Arm64.State)
    (h : PayloadAt a s 344 cur payload xs q mark 16) (len : payload.length = 9) :
    ∃ t, Route engine os.profile a.b c ((scratchLog os.profile a.b cur).map Observation.step) s t ∧
      Staged a t cur payload xs q mark := by
  obtain ⟨u,pre,ready⟩ := stageALPN e c h len
  obtain ⟨v,copy,full⟩ := copyPrefix e c ready 9 (by decide)
  obtain ⟨t,last,done⟩ := exitCopy e c full
  rw [scratchLog,List.map_append,List.map_append]
  exact ⟨_,(pre.append copy).append last,done⟩

end Quic.OnEE.ARM64
