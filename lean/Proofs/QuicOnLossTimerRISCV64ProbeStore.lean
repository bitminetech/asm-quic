import Proofs.QuicOnLossTimerRISCV64ProbeBump
import Proofs.QuicOnLossTimerRISCV64ProbeLookup
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

variable {f : Space → Address}

structure Gate (a : Invocation) (f : Space → Address) (q : Space) (best : Option Space)
    (pc : Nat) (s : RAMMachine) : Prop where
  ready : Ready a s pc
  lead : ProbeLeader f s q.id best
  saved : HasWord s 21 (spaceBase a.b.connection q)

theorem andi (s : RAMMachine) (imm : BitVec 12) (rs : regidx) (rd : Nat) (v : Address)
    (known : ValidReg rd)
    (source : (rX_bits rs).run s = .ok v s) :
    (execute_ITYPE imm rs (r (BitVec.ofNat 5 rd)) .ANDI).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (v &&& sign_extend (m := 64) imm))) := by
  simp only [execute_ITYPE, run_bind, source, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem one_andi {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (known : ReadableReg src) (writes : WritesReg dst) (allow : duringCall (xreg dst)) (v : Address) (has : HasWord s src v)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .ITYPE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .ANDI)) :
    Runs a [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v &&& sign_extend (m := 64) imm)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v &&& sign_extend (m := 64) imm)) (off + instructionWidth off) := by
  apply one_reg entry h site writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact andi _ imm _ dst v writes (stage_reads _ _ _ _ known has)


def probeStoreLog (p : Buffers) : List Event :=
  [⟨p.entry + 142, 2, []⟩]

theorem probeStoreScope (e : Loaded load a) :
    Scoped .linuxRV a.b (probeStoreLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 142) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem probeStore {u : RAMMachine} (e : Loaded load a) (hit : Found a q.id 142 u s)
    (h : ProbeLeader f s q.id best) :
    ∃ z, Runs a (probeStoreLog a.b) s z ∧ Gate a f q best 144 z := by
  have c := hit.ready
  have p57 := c.here
  rw [e.caller] at p57
  have rhs57 : HasWord s 10 (spaceBase a.b.connection q) := hit.base
  obtain ⟨r57,p58⟩ := one_add e p57 (by decide) (lhs := 0) (rhs := 10) (dst := 21)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs57 rfl
  rw [show (0 : Address) + (spaceBase a.b.connection q) = spaceBase a.b.connection q from BitVec.zero_add _] at r57 p58
  let u58 := regStep load.actualEntry 142 s 21 (spaceBase a.b.connection q)
  change At (a := a) load u58 144 at p58
  simp only [observe,e.width] at r57
  refine ⟨u58,?_,⟨⟨(by rw [e.caller];exact p58),(c.sp).regKeep (by decide),
      c.bank,c.framed.mem p58.frame rfl⟩,
    c.view,(c.state).regKeep (by decide),(c.conn).regKeep (by decide)⟩,
    ⟨(h.index).regKeep (by decide),(h.minimum).regKeep (by decide),(h.chosen).regKeep (by decide)⟩,word_set (n := 21) (validReg _ (by decide)) _⟩
  unfold probeStoreLog
  rw [e.entry];exact r57

end Quic.OnLossTimer.RISCV64
