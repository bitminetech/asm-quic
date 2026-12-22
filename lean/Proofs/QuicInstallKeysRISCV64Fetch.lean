import Proofs.QuicInstallKeysRISCV64Sites
import Proofs.QuicInstallKeysRISCV64Regs

noncomputable section
namespace Quic.InstallKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InstallKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

theorem Path.trans {xs ys} (h : Path base s xs t) (g : Path base t ys u) :
    Path base s (xs ++ ys) u := by
  induction h with
  | done => exact g
  | next site pc step _ ih => exact .next site pc step (ih g)

structure At (p : Placement) (base : Address) (s t : RAMMachine) (off : Nat) : Prop where
  pc : t.regs.get? .PC = some (offset base off)
  frame : Frame s t (writes p s)

variable {off n : Nat} {op : instruction}

theorem atEntry (e : Entry p base s perm) : At p base s s 0 :=
  ⟨by simpa [offset] using e.pc, frame_refl _ _⟩

theorem siteFit (h : off ∈ rvSites) : off % 2 = 0 ∧ off+2 ≤ 120 := by
  have fit : ∀ i ∈ rvSites, i % 2 = 0 ∧ i+2 ≤ 120 := by decide +kernel
  exact fit off h

theorem aligned (e : Entry p base s perm) (fit : off % 2 = 0) :
    Sail.BitVec.access (offset base off) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have := e.aligned
  unfold offset
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem At.fetch (h : At p base s t off) (e : Entry p base s perm) (site : off ∈ rvSites) :
    (fetch ()).run t = .ok (if isRVC (halfword off) then .F_RVC (halfword off)
      else .F_Base (halfword (off+2) ++ halfword off)) t := by
  obtain ⟨even,bound⟩ := siteFit site
  have loaded (i : Nat) (hi : i < 120) : (view p t).byteAt (offset base i) =
      (fetchImage .linuxRV)[i]!.toBitVec :=
    (congrArg (fun o : Option (BitVec 8) => o.getD 0) (h.frame.2 _ (e.code i hi))).trans (e.loaded i hi)
  have half (i : Nat) (hi : i+2 ≤ 120) :
      mappedBytes (view p t) (offset base i) 2 = halfword i := by
    rw [mappedBytes_two,addOffset base i 1,loaded (i+1) (by omega),loaded i (by omega)]
    rfl
  have ram := e.fetchRAM t h.frame
  have two := fetch_bytes_from_RAM (offset base off) (ram off 2 (.inl rfl) (by omega))
  rw [half _ (by omega)] at two
  by_cases last : off = 118
  · subst off
    have bad : is_aligned_vaddr (.Virtaddr (offset base 118)) 4 = false := by
      simp [is_aligned_vaddr, Sail.BitVec.toNatInt]
      change ((offset base 118).toNat : Int).tmod (↑(4 : Nat)) ≠ (↑(0 : Nat) : Int)
      rw [← Int.ofNat_tmod]
      have := e.aligned
      have := e.extent
      rw [offset,offset_nat _ _ (by omega)]
      omega
    apply fetch_from_granules t _ _ _ h.pc (aligned e even) (e.controls t h.frame).1
    · intro yes; simp [bad] at yes
    · exact fun _ => two
    · intro _ no
      rw [show isRVC (halfword 118) = true by decide +kernel] at no
      contradiction
  have room : off + 4 ≤ 120 := by omega
  have four := fetch_bytes_from_RAM (offset base off) (ram off 4 (.inr rfl) room)
  have high := fetch_bytes_from_RAM (offset base (off+2)) (ram (off+2) 2 (.inl rfl) (by omega))
  rw [half _ (by omega),← addOffset base off 2] at high
  rw [mappedBytes_four,half off (by omega),addOffset base off 2,half _ (by omega)] at four
  exact fetch_from_granules t _ _ _ h.pc (aligned e even) (e.controls t h.frame).1
    (fun _ => four) (fun _ => two) (fun _ _ => high)

def perform (inst : instruction) : SailM ExecutionResult :=
  match inst with
  | .MUL (rhs, lhs, dst, op) => execute_MUL rhs lhs dst op
  | .UTYPE (imm, dst, op) => execute_UTYPE imm dst op
  | .LOAD (imm, src, dst, signed, size) => execute_LOAD imm src dst signed size
  | .STORE (imm, src, dst, size) => execute_STORE imm src dst size
  | .ITYPE (imm, src, dst, op) => execute_ITYPE imm src dst op
  | .RTYPE (rhs, lhs, dst, op) => execute_RTYPE rhs lhs dst op
  | .SHIFTIOP (imm, src, dst, op) => execute_SHIFTIOP imm src dst op
  | .BTYPE (imm, rhs, lhs, op) => execute_BTYPE imm rhs lhs op
  | .JAL (imm, dst) => execute_JAL imm dst
  | .JALR (imm, src, dst) => execute_JALR imm src dst
  | _ => pure (.Illegal_Instruction ())


theorem At.one (h : At p base s t off) (e : Entry p base s perm) (site : Certified off n op)
    (next : Address)
    (run : (perform op).run (stage t (offset base (off+n))) = .ok (.Retire_Success ()) u)
    (pc : u.regs.get? .nextPC = some next) :
    Path base t [observe (offset base off) off t] (put u .PC next) := by
  have f := h.fetch e site.1
  obtain ⟨zca,cfi⟩ := e.controls _ h.frame
  obtain ⟨raw,d,eq⟩ := site.2.2 t zca cfi (e.mul _ h.frame).1 (e.mul _ h.frame).2
  have effect : (executeLeaf raw).run (stage t (offset base (off+n))) =
      .ok (.Retire_Success ()) u := by
    change (perform (Quic.HeapFree.RISCV64.expand (expand raw))).run _ = _
    rw [eq];exact run
  refine .next site.1 h.pc ?_ (.done _)
  have w := site.2.1
  unfold decodeAt at d
  unfold width at w
  unfold stage at effect
  cases c : isRVC (halfword off)
  · simp only [c,Bool.false_eq_true,if_false] at f d w
    subst n
    rw [← addOffset] at effect
    exact retire_base executeLeaf _ _ _ next h.pc f d effect pc
  · simp only [c,if_true] at f d w
    subst n
    rw [← addOffset] at effect
    exact retire_compressed executeLeaf _ _ _ next h.pc f d effect pc

end Quic.InstallKeys.RISCV64
