import Proofs.QuicOnClientHelloRISCV64GateSites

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
variable {q : Offers} {mark cur : Address} {xs : Wire}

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
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (known : ReadableReg src) (writes : WritesReg dst) (allow : duringCall (xreg dst)) (v : Address) (has : HasWord s src v)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .ITYPE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .ANDI)) :
    Runs a [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v &&& sign_extend (m := 64) imm)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v &&& sign_extend (m := 64) imm)) (off + instructionWidth off) := by
  apply one_reg entry h site dec writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact andi _ imm _ dst v writes (stage_reads _ _ _ _ known has)

def gateLog (b : Buffers) : List Event :=
  [⟨address b.entry 458,fetchWidth (address b.entry 458) 458,[]⟩]

theorem gateScope (e : Loaded l a) : Scoped .linuxRV a.b (gateLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 458)
    (by change 458 + _ ≤ 1482;have := (fw 458).2;omega) (fw 458).1 noAccess) ?_
  exact .empty

theorem gate (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 458 cur xs q mark) :
    ∃ t, Route engine .linuxRV a.b c ((gateLog a.b).map Observation.step) s t ∧
      LoopAt l a t (if xs = [] then 1308 else 462) cur xs q mark := by
  have f := h.scan.exit
  have g := h.scan
  have cmp := one_branch e f.pc (lhs := 19) (rhs := 20) (target := 1308)
    (by decide +kernel) (inst458 s (e.controls _ f.pc.frame).2.2) .ge 850 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) h.cursor g.limit rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have path := cmp.1.path
  change Path engine .linuxRV a.b [_] s _ at path
  have events : [observe (address l.actualEntry 458) 458 s] = gateLog a.b := by rw [← e.located.entry];rfl
  rw [events] at path
  have run := Route.block (c := c) path (gateScope e)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,h.input.done] at cmp run
  by_cases done : xs = []
  · simp only [if_pos done] at cmp run ⊢
    refine ⟨_,run,⟨⟨cmp.2,f.sp.jump,f.bank⟩,g.outside,g.deferred,
      g.conn.jump,g.limit.jump,g.work.jump,g.tls.jump,g.base.jump,
      g.key.jump,g.group.jump,g.flags.jump,g.params⟩,h.input,h.cursor.jump⟩
  · simp only [if_neg done] at cmp run ⊢
    refine ⟨_,run,⟨⟨cmp.2,f.sp.skip,f.bank⟩,g.outside,g.deferred,
      g.conn.skip,g.limit.skip,g.work.skip,g.tls.skip,g.base.skip,
      g.key.skip,g.group.skip,g.flags.skip,g.params⟩,h.input,h.cursor.skip⟩

end Quic.OnClientHello.RISCV64
