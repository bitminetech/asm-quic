import Proofs.QuicOnEERISCV64CopyRound

noncomputable section
namespace Quic.OnEE.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnEE.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
variable {q : Pending} {mark cur : Address} {payload xs : Wire}

def copyLog (b : Buffers) (cur : Address) : Nat → List Event
  | 0 => []
  | i+1 => copyLog b cur i ++ roundLog b cur i

theorem copyPrefix (e : Loaded l a) (c : Children RAMMachine)
    (h : CopyAt l a s cur payload xs q mark 0) (n : Nat) (hn : n ≤ 9) :
    ∃ t, Route engine .linuxRV a.b c ((copyLog a.b cur n).map Observation.step) s t ∧
      CopyAt l a t cur payload xs q mark n := by
  induction n with
  | zero => exact ⟨s,.block (.nil _) Scoped.empty,h⟩
  | succ i ih =>
    obtain ⟨u,pre,state⟩ := ih (by omega)
    obtain ⟨t,step,next⟩ := copyRound e c state hn
    rw [copyLog,List.map_append]
    exact ⟨_,pre.append step,next⟩

def copyExitLog (b : Buffers) : List Event :=
  [⟨address b.entry 252,fetchWidth (address b.entry 252) 252,[]⟩]

theorem copyExitScope (e : Loaded l a) : Scoped .linuxRV a.b (copyExitLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 252)
    (by change 252 + _ ≤ 388;have := (fw 252).2;omega) (fw 252).1 noAccess) ?_
  exact .empty

structure Staged (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (cur : Address) (payload xs : Wire)
    (q : Pending) (mark : Address) : Prop where
  stage : Staging l a s 272 cur payload xs q mark 9
  base : HasWord s 6 a.b.tls

theorem exitCopy (e : Loaded l a) (c : Children RAMMachine)
    (h : CopyAt l a s cur payload xs q mark 9) :
    ∃ t, Route engine .linuxRV a.b c ((copyExitLog a.b).map Observation.step) s t ∧
      Staged l a t cur payload xs q mark := by
  have st := h.stage
  have g := st.loop.scan
  have f := g.exit
  have taken := one_branch e f.pc (lhs := 5) (rhs := 0) (target := 272)
    (by decide +kernel) (inst252 s (e.controls _ f.pc.frame).2.2) .eq 20 0 0
    (.inr (validReg _ (by decide))) (.inl rfl) h.left rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  let t := jumpStep l.actualEntry 252 s (address l.actualEntry 272)
  have pc : At (a := a) l t 272 := taken.2
  have path : Path engine .linuxRV a.b (copyExitLog a.b) s t := by
    unfold copyExitLog
    rw [e.located.entry];exact taken.1.path
  refine ⟨t,.block path (copyExitScope e),⟨⟨⟨⟨pc,f.sp.jump,f.bank⟩,g.outside,g.deferred,
    g.conn.jump,g.limit.jump,g.work.jump,g.flags.jump,?_⟩,st.loop.input,st.loop.cursor.jump⟩,
    st.input,st.size,st.count,st.copied⟩,h.base.jump⟩
  intro data eq
  obtain ⟨lo,hi⟩ := g.params data eq
  exact ⟨lo.jump,hi.jump⟩

def scratchLog (b : Buffers) (cur : Address) :=
  stageALPNLog b ++ copyLog b cur 9 ++ copyExitLog b

theorem copyALPN (e : Loaded l a) (c : Children RAMMachine)
    (h : PayloadAt l a s 238 cur payload xs q mark 16) (len : payload.length = 9) :
    ∃ t, Route engine .linuxRV a.b c ((scratchLog a.b cur).map Observation.step) s t ∧
      Staged l a t cur payload xs q mark := by
  obtain ⟨u,pre,ready⟩ := stageALPN e c h len
  obtain ⟨v,copy,full⟩ := copyPrefix e c ready 9 (by decide)
  obtain ⟨t,last,done⟩ := exitCopy e c full
  rw [scratchLog,List.map_append,List.map_append]
  exact ⟨_,(pre.append copy).append last,done⟩

end Quic.OnEE.RISCV64
