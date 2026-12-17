import Proofs.QuicShellWaitRISCV64Branches
import Proofs.QuicShellWaitFlow

noncomputable section
namespace Quic.ShellTime.RISCV64.WaitProof
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (r Holds alignedOffset wordRegs read2 write2 add_immediate
  read5 read6 read9 read10 read11 read18 write5 write6 write9 write10 write11 write18
  executeLoad run_store_word)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}



set_option maxHeartbeats 450000
open Quic.ShellSockaddr.RISCV64 (read)

def clockArea (c : Layout) : Region := ⟨plus c.stack 160,16⟩

theorem clockAreaValid (e : Loaded c l p s) : (clockArea c).Valid := by
  have off := Quic.HeapAlloc.Registered.offset_nat e.stackValid (d := 160) (w := 16) (by change 160+16 ≤ 176; decide) (by decide)
  change (plus c.stack 160).toNat = c.stack.toNat + 160 at off
  change (plus c.stack 160).toNat + 16 ≤ 2^64
  have valid : c.stack.toNat + 176 ≤ 2^64 := e.stackValid
  omega

theorem possible {pc : Address} (atPC : t.regs.get? .PC = some pc)
    (ans : Answer) (v : Word) (out : RAMMachine)
    (value : Wait.returned .linux v ans)
    (written : Wait.Written (args t)
      (fun x => word out (c.locate p x)) ans)
    (timespec : TimespecBytes c out ans)
    (frame : ∀ x, ¬ writes c p t x → out.mem[x.toNat]? = t.mem[x.toNat]?)
    (high : ∀ i, 2^64 ≤ i → out.mem[i]? = t.mem[i]?)
    (resident : RetainsRAM t out) : ∃ u, Reply c p t ans u := by
  refine ⟨{(put (put (put t .x10 v) .nextPC (pc+4)) .PC (pc+4)) with mem := out.mem},
    ⟨v,pc,atPC,value,rfl⟩,?_,?_,frame,high,resident⟩
  · cases ans <;> exact written
  · cases ans <;> exact timespec

theorem failedPossible {pc : Address} (atPC : t.regs.get? .PC = some pc) (code : Word) :
    ∃ u, Reply c p t (.failure code) u :=
  possible atPC _ code t rfl trivial trivial (fun _ _ => rfl) (fun _ _ => rfl) (.refl _)

theorem pollPossible {pc : Address} (atPC : t.regs.get? .PC = some pc) (value : Word) :
    ∃ u, Reply c p t (.word value) u :=
  possible atPC _ value t rfl trivial trivial (fun _ _ => rfl) (fun _ _ => rfl) (.refl _)

theorem timePossible (e : Loaded c l p s) {pc : Address}
    (atPC : t.regs.get? .PC = some pc) (sample : Timespec)
    (number : (args t).number = 113) (base : (args t).a1 = Wait.scratch .linuxRV p) :
    ∃ u, Reply c p t (.time sample) u := by
  let a := plus c.stack 160
  let b := plus c.stack 168
  let n := BitVec.ofNat 64 sample.nanos.val
  let first := patchWord t a sample.seconds
  let out := patchWord first b n
  have resident : RetainsRAM t out :=
    (RetainsRAM.patchList t a (List.range 8) (fun i => (sample.seconds >>> (8 * i)).setWidth 8)).trans
      (RetainsRAM.patchList first b (List.range 8) (fun i => (n >>> (8 * i)).setWidth 8))
  have valid := clockAreaValid e
  have second : b = a+8 := by simp [a,b,plus,BitVec.add_assoc]
  have unchanged : ∀ i < 8, out.mem[(plus a i).toNat]? = first.mem[(plus a i).toNat]? := by
    intro i hi
    apply patchWord_outside
    intro j hj eq
    have equal := BitVec.eq_of_toNat_eq eq
    rw [second] at equal
    have bad := congrArg (fun x : Word => (x-a).toNat) equal
    change (a+BitVec.ofNat 64 i-a).toNat = (a+8+BitVec.ofNat 64 j-a).toNat at bad
    rw [BitVec.add_assoc a,BitVec.add_comm a,BitVec.add_sub_cancel,BitVec.add_comm a,BitVec.add_sub_cancel] at bad
    change (BitVec.ofNat 64 i).toNat = (BitVec.ofNat 64 8 + BitVec.ofNat 64 j).toNat at bad
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at bad
    omega
  have same : word out a = word first a := wordCongr unchanged
  refine possible atPC _ 0 out rfl ?_ ?_ ?_ ?_ resident
  · have lo : c.locate p (args t).a1 = a := by
      rw [base]
      change c.stack + (p.frame .wait .linuxRV + 160 - p.frame .wait .linuxRV) = c.stack + 160
      bv_omega
    have hi : c.locate p ((args t).a1 + 8) = b := by
      rw [base]
      change c.stack + (p.frame .wait .linuxRV + 160 + 8 - p.frame .wait .linuxRV) = c.stack + 168
      bv_omega
    simp only [Wait.Written,lo,hi]
    exact ⟨same.trans (wordWrite _ _ _),wordWrite _ _ _⟩
  · refine ⟨?_,patchWord_byte _ _ _⟩
    intro i hi
    exact (unchanged i hi).trans (patchWord_byte t a sample.seconds i hi)
  · intro x hx
    rw [writes,number,if_pos rfl] at hx
    refine (patchWord_outside first b n _ ?_).trans (patchWord_outside t a sample.seconds _ ?_)
    · intro i hi eq
      apply hx
      rw [BitVec.eq_of_toNat_eq eq,second]
      exact offset_in valid (inside_offset valid (d := 8) (w := 8) (by change 8+8 ≤ 16; decide) (by decide)) hi
    · intro i hi eq
      apply hx
      rw [BitVec.eq_of_toNat_eq eq]
      exact offset_in valid (show inside (clockArea c) a 16 from ⟨Nat.le_refl _,Nat.le_refl _⟩) (show i < 16 by omega)
  · intro i big
    have apart (x : Address) : i ≠ x.toNat := by have := x.isLt;omega
    exact (patchWord_outside first b n i (fun _ _ => apart _)).trans
      (patchWord_outside t a sample.seconds i (fun _ _ => apart _))

end Quic.ShellTime.RISCV64.WaitProof
