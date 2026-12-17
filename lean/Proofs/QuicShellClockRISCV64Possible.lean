import Proofs.QuicShellClockRISCV64Patch
import Proofs.QuicShellClockFlow

noncomputable section
namespace Quic.ShellTime.RISCV64.ClockProof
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

def dest (s : RAMMachine) := Clock.destination .linuxRV .kernel (args s)
def clockArea (c : Layout) : Region := ⟨plus c.stack 112,16⟩

theorem clockAreaValid (e : Loaded c l p s) : (clockArea c).Valid := by
  have off := Quic.HeapAlloc.Registered.offset_nat e.stackValid (d := 112) (w := 16) (by change 112+16 ≤ 128; decide) (by decide)
  change (plus c.stack 112).toNat = c.stack.toNat + 112 at off
  change (plus c.stack 112).toNat + 16 ≤ 2^64
  have valid : c.stack.toNat + 128 ≤ 2^64 := e.stackValid
  omega

theorem possible {pc : Address} (atPC : t.regs.get? .PC = some pc)
    (ans : Answer) (v : Word) (out : RAMMachine)
    (value : Clock.returned .linux v ans)
    (written : Clock.Written .linux (dest t)
      (fun x => word out (c.locate p x)) (fun x => read out (c.physical x)) ans)
    (timespec : TimespecBytes c out ans)
    (frame : ∀ x, ¬ writes c p t ans x → out.mem[x.toNat]? = t.mem[x.toNat]?)
    (high : ∀ i, 2^64 ≤ i → out.mem[i]? = t.mem[i]?)
    (resident : RetainsRAM t out) : ∃ u, Reply c p t ans u := by
  refine ⟨{(put (put (put t .x10 v) .nextPC (pc+4)) .PC (pc+4)) with mem := out.mem},
    ⟨v,pc,atPC,value,rfl⟩,?_,?_,frame,high,resident⟩
  · cases ans <;> exact written
  · cases ans <;> exact timespec

theorem failedPossible {pc : Address} (atPC : t.regs.get? .PC = some pc) (code : Word) :
    ∃ u, Reply c p t (.failure code) u :=
  possible atPC _ code t rfl trivial trivial (fun _ _ => rfl) (fun _ _ => rfl) (.refl _)

theorem deliveredPossible (e : Loaded c l p s) {pc : Address}
    (atPC : t.regs.get? .PC = some pc)
    (bytes : ShellClock.Bytes) (number : (args t).number = 278)
    (valid : (dest t).Valid) (fits : bytes.length ≤ (dest t).size)
    (within : ∀ v, (dest t).Contains v → (p.buffer .clock).Contains v) :
    ∃ u, Reply c p t (.delivered bytes) u := by
  let loc := fun i => c.physical (plus (dest t).base i)
  have inside (i : Nat) (hi : i < bytes.length) :
      (p.buffer .clock).Contains (plus (dest t).base i) :=
    within _ (offset_in valid
      (show Quic.HeapFree.Registered.inside (dest t) (dest t).base (dest t).size from
        ⟨Nat.le_refl _,Nat.le_refl _⟩) (Nat.lt_of_lt_of_le hi fits))
  obtain ⟨out,keep,seen,away⟩ := writer.install t bytes loc (fun i hi j hj eq =>
    Clock.distinctDest valid fits i hi j hj (e.injective _ _ (inside i hi) (inside j hj) eq))
  refine possible atPC _ (BitVec.ofNat 64 bytes.length) out rfl ⟨fits,?_⟩ trivial ?_ keep.2.2 keep.1
  · intro i hi
    have same : out.mem[(loc i).toNat]? = some bytes[i] := seen i hi
    change (out.mem[(loc i).toNat]?).getD 0 = _
    rw [same];rfl
  · intro x hx
    apply away x
    intro i hi eq
    apply hx
    rw [writes,number,if_neg (by decide)]
    exact ⟨_,Clock.insideDest valid fits i hi,eq.symm⟩

theorem timePossible (e : Loaded c l p s) {pc : Address}
    (atPC : t.regs.get? .PC = some pc) (sample : Timespec)
    (number : (args t).number = 113) (base : (dest t).base = Clock.scratch .linuxRV p) :
    ∃ u, Reply c p t (.time sample) u := by
  let a := plus c.stack 112
  let b := plus c.stack 120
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
  · have neq : Clock.scratch .linuxRV p + 8 ≠ Clock.scratch .linuxRV p := by bv_omega
    simp only [Clock.Written,base,Layout.locate,if_true,if_neg neq]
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
      exact Clock.insideDest valid (Nat.le_refl 16) i (by omega)
  · intro i big
    have apart (x : Address) : i ≠ x.toNat := by have := x.isLt;omega
    exact (patchWord_outside first b n i (fun _ _ => apart _)).trans
      (patchWord_outside t a sample.seconds i (fun _ _ => apart _))

end Quic.ShellTime.RISCV64.ClockProof
