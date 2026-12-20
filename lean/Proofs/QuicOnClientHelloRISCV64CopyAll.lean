import Proofs.QuicOnClientHelloRISCV64CopyRound

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

structure Staged (k : Matcher) (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (cur : Address) (payload xs : Wire)
    (q : Offers) (mark : Address) : Prop where
  stage : Staging l a s (copyPC k + 20) cur payload xs q mark payload.length
  base : HasWord s 6 a.b.stage

namespace Sig

def copyExitLog (b : Buffers) : List Event :=
  [⟨address b.entry 1184,fetchWidth (address b.entry 1184) 1184,[]⟩]

theorem copyExitScope (e : Loaded l a) : Scoped .linuxRV a.b (copyExitLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1184)
    (by change 1184 + _ ≤ 1482;have := (fw 1184).2;omega) (fw 1184).1 noAccess) ?_
  exact .empty

theorem exitCopy (e : Loaded l a) (c : Children RAMMachine)
    (h : CopyAt .signature l a s cur payload xs q mark payload.length) :
    ∃ t, Route engine .linuxRV a.b c ((copyExitLog a.b).map Observation.step) s t ∧
      Staged .signature l a t cur payload xs q mark := by
  have st := h.stage
  have g := st.loop.scan
  have f := g.exit
  have zero : HasWord s 5 0 := by simpa only [Nat.sub_self] using h.left
  have taken := one_branch e f.pc (lhs := 5) (rhs := 0) (target := 1204)
    (by decide +kernel) (inst1184 s (e.controls _ f.pc.frame).2.2) .eq 20 0 0
    (.inr (validReg _ (by decide))) (.inl rfl) zero rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  let t := jumpStep l.actualEntry 1184 s (address l.actualEntry 1204)
  have pc : At (a := a) l t 1204 := taken.2
  have path : Path engine .linuxRV a.b (copyExitLog a.b) s t := by
    unfold copyExitLog
    rw [e.located.entry];exact taken.1.path
  exact ⟨t,.block path (copyExitScope e),⟨⟨g.jump pc,st.loop.input,st.loop.cursor.jump⟩,
    st.input,st.size,st.count,st.copied⟩,h.base.jump⟩

end Sig

namespace Alpn

def copyExitLog (b : Buffers) : List Event :=
  [⟨address b.entry 1250,fetchWidth (address b.entry 1250) 1250,[]⟩]

theorem copyExitScope (e : Loaded l a) : Scoped .linuxRV a.b (copyExitLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1250)
    (by change 1250 + _ ≤ 1482;have := (fw 1250).2;omega) (fw 1250).1 noAccess) ?_
  exact .empty

theorem exitCopy (e : Loaded l a) (c : Children RAMMachine)
    (h : CopyAt .alpn l a s cur payload xs q mark payload.length) :
    ∃ t, Route engine .linuxRV a.b c ((copyExitLog a.b).map Observation.step) s t ∧
      Staged .alpn l a t cur payload xs q mark := by
  have st := h.stage
  have g := st.loop.scan
  have f := g.exit
  have zero : HasWord s 5 0 := by simpa only [Nat.sub_self] using h.left
  have taken := one_branch e f.pc (lhs := 5) (rhs := 0) (target := 1270)
    (by decide +kernel) (inst1250 s (e.controls _ f.pc.frame).2.2) .eq 20 0 0
    (.inr (validReg _ (by decide))) (.inl rfl) zero rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  let t := jumpStep l.actualEntry 1250 s (address l.actualEntry 1270)
  have pc : At (a := a) l t 1270 := taken.2
  have path : Path engine .linuxRV a.b (copyExitLog a.b) s t := by
    unfold copyExitLog
    rw [e.located.entry];exact taken.1.path
  exact ⟨t,.block path (copyExitScope e),⟨⟨g.jump pc,st.loop.input,st.loop.cursor.jump⟩,
    st.input,st.size,st.count,st.copied⟩,h.base.jump⟩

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

theorem copyPrefix (k : Matcher) (e : Loaded l a) (c : Children RAMMachine)
    (h : CopyAt k l a s cur payload xs q mark 0) (n : Nat) (hn : n ≤ payload.length) :
    ∃ t, Route engine .linuxRV a.b c ((copyLog k a.b cur n).map Observation.step) s t ∧
      CopyAt k l a t cur payload xs q mark n := by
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

theorem copyAll (k : Matcher) (e : Loaded l a) (c : Children RAMMachine)
    (h : CopyAt k l a s cur payload xs q mark 0) :
    ∃ t, Route engine .linuxRV a.b c ((stageLog k a.b cur payload.length).map Observation.step) s t ∧
      Staged k l a t cur payload xs q mark := by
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
    (stageLog k b cur n).length = 7*n + 1 := by
  have exactSize : (copyLog k b cur n).length = 7*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [copyLog,List.length_append,ih,Nat.mul_succ]
      cases k <;> rfl
  rw [stageLog,List.length_append,exactSize]
  cases k <;> rfl

end Quic.OnClientHello.RISCV64
