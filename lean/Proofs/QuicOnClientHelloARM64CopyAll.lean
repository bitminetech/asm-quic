import Proofs.QuicOnClientHelloARM64CopyRound

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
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
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

structure Staged (k : Matcher) (a : Invocation os) (s : Arm64.State) (cur : Address) (payload xs : Wire)
    (q : Offers) (mark : Address) : Prop where
  stage : Staging a s (copyPC k + 20) cur payload xs q mark payload.length
  base : reg s 10 = a.b.stage

namespace Sig

def copyExitLog (b : Buffers) : List Event :=
  [⟨b.entry+1708,4,[]⟩]

theorem copyExitScope (e : Loaded l a) : Scoped os.profile a.b (copyExitLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1708)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem exitCopy (e : Loaded l a) (c : Children Arm64.State)
    (h : CopyAt .signature a s cur payload xs q mark payload.length) :
    ∃ t, Route engine os.profile a.b c ((copyExitLog a.b).map Observation.step) s t ∧
      Staged .signature a t cur payload xs q mark := by
  have st := h.stage
  have g := st.loop.scan
  have f := g.exit
  have zero : reg s 9 = 0 := by rw [h.left,Nat.sub_self];rfl
  have p0 : s.pc = a.b.entry+1708 := f.pc
  let t := {s with pc := s.pc+20}
  have path : Path engine os.profile a.b (copyExitLog a.b) s t := by
    have step := at_inst1708 e f.frame f.live p0
    rw [inst1708,if_pos zero] at step
    exact step
  have pc : t.pc = a.b.entry + 1728 := by
    change s.pc+20 = _
    rw [p0,BitVec.add_assoc];rfl
  exact ⟨t,.block path (copyExitScope e),⟨⟨⟨⟨f.frame,f.live,pc,f.sp,f.ambient,f.bank⟩,
    g.outside,g.deferred,g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,st.loop.input,st.loop.cursor⟩,
    st.input,st.size,st.count,st.copied⟩,h.base⟩

end Sig

namespace Alpn

def copyExitLog (b : Buffers) : List Event :=
  [⟨b.entry+1800,4,[]⟩]

theorem copyExitScope (e : Loaded l a) : Scoped os.profile a.b (copyExitLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1800)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem exitCopy (e : Loaded l a) (c : Children Arm64.State)
    (h : CopyAt .alpn a s cur payload xs q mark payload.length) :
    ∃ t, Route engine os.profile a.b c ((copyExitLog a.b).map Observation.step) s t ∧
      Staged .alpn a t cur payload xs q mark := by
  have st := h.stage
  have g := st.loop.scan
  have f := g.exit
  have zero : reg s 9 = 0 := by rw [h.left,Nat.sub_self];rfl
  have p0 : s.pc = a.b.entry+1800 := f.pc
  let t := {s with pc := s.pc+20}
  have path : Path engine os.profile a.b (copyExitLog a.b) s t := by
    have step := at_inst1800 e f.frame f.live p0
    rw [inst1800,if_pos zero] at step
    exact step
  have pc : t.pc = a.b.entry + 1820 := by
    change s.pc+20 = _
    rw [p0,BitVec.add_assoc];rfl
  exact ⟨t,.block path (copyExitScope e),⟨⟨⟨⟨f.frame,f.live,pc,f.sp,f.ambient,f.bank⟩,
    g.outside,g.deferred,g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,st.loop.input,st.loop.cursor⟩,
    st.input,st.size,st.count,st.copied⟩,h.base⟩

end Alpn

def copyStepLog (k : Matcher) (b : Buffers) (cur : Address) (i : Nat) :=
  match k with
  | .signature => Sig.roundLog b cur i
  | .alpn => Alpn.roundLog b cur i

def copyLog (k : Matcher) (b : Buffers) (cur : Address) : Nat → List Event
  | 0 => []
  | i+1 => copyLog k b cur i ++ copyStepLog k b cur i

def copyExitLog (k : Matcher) (b : Buffers) :=
  match k with
  | .signature => Sig.copyExitLog b
  | .alpn => Alpn.copyExitLog b

theorem copyPrefix (k : Matcher) (e : Loaded l a) (c : Children Arm64.State)
    (h : CopyAt k a s cur payload xs q mark 0) (n : Nat) (hn : n ≤ payload.length) :
    ∃ t, Route engine os.profile a.b c ((copyLog k a.b cur n).map Observation.step) s t ∧
      CopyAt k a t cur payload xs q mark n := by
  induction n with
  | zero => exact ⟨s,.block (.nil _) Scoped.empty,h⟩
  | succ i ih =>
    obtain ⟨u,pre,state⟩ := ih (by omega)
    rw [copyLog,List.map_append]
    cases k with
    | signature =>
      obtain ⟨t,step,done⟩ := Sig.copyRound e c state hn
      exact ⟨_,pre.append step,done⟩
    | alpn =>
      obtain ⟨t,step,done⟩ := Alpn.copyRound e c state hn
      exact ⟨_,pre.append step,done⟩

def stageLog (k : Matcher) (b : Buffers) (cur : Address) (n : Nat) :=
  copyLog k b cur n ++ copyExitLog k b

theorem copyAll (k : Matcher) (e : Loaded l a) (c : Children Arm64.State)
    (h : CopyAt k a s cur payload xs q mark 0) :
    ∃ t, Route engine os.profile a.b c ((stageLog k a.b cur payload.length).map Observation.step) s t ∧
      Staged k a t cur payload xs q mark := by
  obtain ⟨u,pre,state⟩ := copyPrefix k e c h _ (Nat.le_refl payload.length)
  rw [stageLog,List.map_append]
  cases k with
  | signature =>
    obtain ⟨t,step,done⟩ := Sig.exitCopy e c state
    exact ⟨_,pre.append step,done⟩
  | alpn =>
    obtain ⟨t,step,done⟩ := Alpn.exitCopy e c state
    exact ⟨_,pre.append step,done⟩

theorem stageCost (k : Matcher) (b : Buffers) (cur : Address) (n : Nat) :
    (stageLog k b cur n).length = 5*n + 1 := by
  have exactSize : (copyLog k b cur n).length = 5*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [copyLog,List.length_append,ih,Nat.mul_succ]
      cases k <;> rfl
  rw [stageLog,List.length_append,exactSize]
  cases k <;> rfl

end Quic.OnClientHello.ARM64
