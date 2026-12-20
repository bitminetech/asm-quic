import Proofs.QuicOnEEX86CopyRound

namespace Quic.OnEE.X86_64
open X86
open Quic.Baseline Quic.OnEE.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.TPRead (Wire)
variable {q : Pending} {mark cur : Address} {payload xs : Wire}

def copyLog (b : Buffers) (cur : Address) : Nat → List Event
  | 0 => []
  | i+1 => copyLog b cur i ++ roundLog b cur i

theorem copyPrefix (e : Loaded l a) (c : Children Cpu)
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
  [⟨b.entry+433,2,[]⟩]

theorem copyExitScope (e : Loaded l a) : Scoped os.profile a.b (copyExitLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 433)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

structure Staged (a : Invocation os) (s : Cpu) (cur : Address) (payload xs : Wire)
    (q : Pending) (mark : Address) : Prop where
  stage : Staging a s 435 cur payload xs q mark 9

theorem exitCopy (e : Loaded l a) (c : Children Cpu)
    (h : CopyAt a s cur payload xs q mark 9) :
    ∃ t, Route engine os.profile a.b c ((copyExitLog a.b).map Observation.step) s t ∧
      Staged a t cur payload xs q mark := by
  have st := h.stage
  have g := st.loop.scan
  have f := g.exit
  have zero : s.regs.rcx = 0 := h.left
  let t := {s with rip := s.rip+2}
  have step : X86.step Quic.TPWrite.X86_64.moveByte s = t :=
    Quic.TPWrite.X86_64.emptyStep s f.live zero
  have p0 : s.rip = a.b.entry + 433 := f.pc
  have path : Path engine os.profile a.b [observe s Quic.TPWrite.X86_64.moveByte] s t :=
    wrapperAt e.geometry (size os _) 433 _ (by decide) (Framed.text e f.frame).wrapper
      f.pc f.live (by decide +kernel) step (.nil _)
  have events : [observe s Quic.TPWrite.X86_64.moveByte] = copyExitLog a.b := by
    simp [observe,Quic.TPWrite.X86_64.moveByte,copyExitLog,p0,zero]
  rw [events] at path
  have pc : t.rip = a.b.entry + 435 := by
    change s.rip+2 = _
    rw [p0,BitVec.add_assoc];rfl
  exact ⟨t,.block path (copyExitScope e),⟨⟨⟨⟨f.frame,f.live,pc,f.sp,f.ambient,f.bank⟩,
    g.outside,g.deferred,g.conn,g.limit,g.work,g.flags,g.direction,g.params⟩,st.loop.input,st.loop.cursor⟩,
    st.input,st.size,st.count,st.copied⟩⟩

def scratchLog (p : Profile) (b : Buffers) (cur : Address) :=
  stageALPNLog p b ++ copyLog b cur 9 ++ copyExitLog b

theorem copyALPN (e : Loaded l a) (c : Children Cpu)
    (h : PayloadAt a s 415 cur payload xs q mark 16) (len : payload.length = 9) :
    ∃ t, Route engine os.profile a.b c ((scratchLog os.profile a.b cur).map Observation.step) s t ∧
      Staged a t cur payload xs q mark := by
  obtain ⟨u,pre,ready⟩ := stageALPN e c h len
  obtain ⟨v,copy,full⟩ := copyPrefix e c ready 9 (by decide)
  obtain ⟨t,last,done⟩ := exitCopy e c full
  rw [scratchLog,List.map_append,List.map_append]
  exact ⟨_,(pre.append copy).append last,done⟩

end Quic.OnEE.X86_64
