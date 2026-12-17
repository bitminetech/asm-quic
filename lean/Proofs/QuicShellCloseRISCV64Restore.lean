import Proofs.QuicShellCloseRISCV64Save

noncomputable section
namespace Quic.ShellClose.RISCV64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (r Holds alignedOffset wordRegs read2 write2 add_immediate
  executeLoad run_store_word)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}

open Quic.ShellInit.RISCV64 (savedRegs)
open Quic.ShellAddress.RISCV64 (return_to_link)

structure Restoring (c : Layout) (p : Key) (s start t : RAMMachine) (n k : Nat) : Prop
    extends At c p s t n 13 (74+2*k) where
  restored : ∀ reg ∈ savedRegs.take k, t.regs.get? reg = s.regs.get? reg
  status : t.regs.get? .x10 = some 0
  memory : t.mem = start.mem

def restoreEvent (p : Key) (i : Nat) :=
  cpu .linuxRV p 0 (74+2 * i) 2 (.frame .read (8 * i) 8)

theorem restoreTrace {start : RAMMachine} (e : Loaded c l p s)
    (f : Restoring c p s start t n k) (bound : k < 13)
    (site : 74+2*k ∈ offsets) (rd : regidx) (imm : BitVec 12) (inst : instruction)
    (dec : DecodedAt c p t (74+2*k) 2 inst)
    (exec : executeSite inst = execute_LOAD imm (r 2) rd false 8)
    (offset : sign_extend (m := 64) imm = BitVec.ofNat 64 (8*k))
    (reg : Register) {value : RegisterType reg} (ini : s.regs.get? reg = some value)
    (write : ∀ u, (wX_bits rd (spill s k)).run u = .ok () (put u reg value))
    (nn : .nextPC ≠ reg) (ns : .x2 ≠ reg) (nx : .x10 ≠ reg)
    (order : savedRegs.take (k+1) = savedRegs.take k ++ [reg]) :
    ∃ u, Segment (engine p) p.ret t [restoreEvent p k] u ∧
      Restoring c p s start u n (k+1) := by
  let off := 74+2*k
  let u := stage p t off 2
  let v := put u reg value
  have fu := f.toSaved.nextPC p off 2
  have fv : Saved c s v n 13 := fu.restore reg ini
  have hsp : u.regs.get? .x2 = some (p.frame .linuxRV) :=
    (read_put_other _ .nextPC .x2 _ (by decide)).trans f.sp
  have seen := e.restore u fu.stable (8*k) (by omega) (by omega) _ (fu.saved k bound)
  have effect : (executeSite inst).run u = .ok (.Retire_Success ()) v := by
    rw [exec]
    refine executeLoad _ _ _ _ _ _ ?_ (write u)
    rw [offset]
    exact grantRead e fu.stable _ (read2 _ _ hsp) seen (alignedOffset _ _ (stackAlign e.geometry) (by omega))
  have npc : v.regs.get? .nextPC = some (plus p.entry (off+2)) :=
    (read_put_other _ _ _ _ nn).trans (read_put _ _ _)
  have obs : observe p t = some ⟨plus p.entry off,2,[(.read,plus (p.frame .linuxRV) (8*k),8)]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt p.entry (74+2*k) (by omega)]
    rw [if_neg (by omega),if_pos (by omega),f.sp,show 4*(74+2*k-74) = 8*k by omega]
    rfl
  refine ⟨_,cpuStep e site f.pc (by omega) obs
    (retireAt e f.stable f.pc site dec effect npc) (.nil _),
    ⟨⟨fv.putReg .PC _ (by decide),?_,?_⟩,?_,?_,f.memory⟩⟩
  · rw [show 74+2*(k+1) = off+2 by unfold off;omega]
    exact read_put _ _ _
  · exact (read_put_other v .PC .x2 _ (by decide)).trans ((read_put_other _ _ _ _ ns).trans hsp)
  · intro q hq
    have mem := List.mem_of_mem_take hq
    have a : q ≠ .PC := by intro he;subst q;revert mem;decide
    have b : q ≠ .nextPC := by intro he;subst q;revert mem;decide
    rw [read_put_other _ _ _ _ a]
    by_cases same : q = reg
    · subst q; exact (read_put _ _ _).trans ini.symm
    · rw [order,List.mem_append,List.mem_singleton] at hq
      exact (read_put_other _ _ _ _ same).trans
        ((read_put_other _ _ _ _ b).trans (f.restored q (hq.resolve_right same)))
  · exact (read_put_other _ .PC .x10 _ (by decide)).trans
      ((read_put_other _ _ _ _ nx).trans
       ((read_put_other _ .nextPC .x10 _ (by decide)).trans f.status))

def returnTrace (p : Key) :=
  [cpu .linuxRV p 0 100 2 .none,cpu .linuxRV p 0 102 2 .none]

theorem release {start : RAMMachine} (e : Loaded c l p s)
    (f : Restoring c p s start t n 13) :
    ∃ u, Segment (engine p) p.ret t (returnTrace p) u ∧ Saved c s u n 13 ∧
      u.regs.get? .PC = some p.ret ∧ ABI s u ∧ u.regs.get? .x10 = some 0 ∧ u.mem = start.mem := by
  let u := stage p t 100 2
  let v := put u .x2 p.sp
  have fu := f.toSaved.nextPC p 100 2
  have fv : Saved c s v n 13 := fu.putReg .x2 _ (by decide)
  have sp : u.regs.get? .x2 = some (p.frame .linuxRV) :=
    (read_put_other _ .nextPC .x2 _ (by decide)).trans f.sp
  have effect : (executeSite (.C_ADDI16SP 7)).run u = .ok (.Retire_Success ()) v := by
    change (execute_ITYPE 112 (r 2) (r 2) .ADDI).run u = _
    refine add_immediate _ _ _ _ (read2 _ _ sp) ?_
    change (wX_bits (r 2) (p.sp - 112 + 112)).run u = _
    rw [BitVec.sub_add_cancel]
    exact write2 _ _
  have dec : DecodedAt c p t 100 2 (.C_ADDI16SP 7) :=
    .compressed _ (by decide) (Quic.ShellInit.RISCV64.decode76 _ (zca e f.stable))
  have obs : observe p t = some ⟨plus p.entry 100,2,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 100 (by decide)]
    rfl
  have npc : v.regs.get? .nextPC = some (plus p.entry 102) :=
    (read_put_other _ .x2 .nextPC _ (by decide)).trans (read_put _ _ _)
  let a := put v .PC (plus p.entry 102)
  let b := stage p a 102 2
  let d := put b .nextPC p.ret
  have fa : Saved c s a n 13 := fv.putReg .PC _ (by decide)
  have fb := fa.nextPC p 102 2
  have fd : Saved c s d n 13 := fb.putReg .nextPC _ (by decide)
  have pc : a.regs.get? .PC = some (plus p.entry 102) := read_put _ _ _
  have jump : (executeSite (.C_JR (r 1))).run b = .ok (.Retire_Success ()) d :=
    return_to_link b p.ret (plus p.entry 104) ((fb.stable.controls _ (by decide)).trans e.ret)
      (read_put _ _ _) e.retAligned (zca e fb.stable) (noLanding e fb.stable)
  have jd : DecodedAt c p a 102 2 (.C_JR (r 1)) :=
    .compressed _ (by decide) (Quic.ShellInit.RISCV64.decode78 _ (zca e fa.stable))
  have obs' : observe p a = some ⟨plus p.entry 102,2,[]⟩ := by
    simp only [observe,pc,Bind.bind,Option.bind,offsetAt _ 102 (by decide)]
    rfl
  let z := put d .PC p.ret
  have final : Saved c s z n 13 := fd.putReg .PC _ (by decide)
  refine ⟨z,cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) dec effect npc)
    (cpuStep e (by decide) pc (by decide) obs'
      (retireAt e fa.stable pc (by decide) jd jump (read_put _ _ _)) (.nil _)),
    final,read_put _ _ _,⟨(read_put _ _ _).trans e.ret.symm,?_⟩,?_,f.memory⟩
  · intro q h
    by_cases scratch : q ∈ mutableRegs
    · simp only [mutableRegs,List.mem_cons,List.not_mem_nil,or_false,not_or] at scratch h
      have choices : q = .x2 ∨ q = .x9 ∨ q = .x18 ∨ q = .x19 := by
        grind
      rcases choices with rfl|rfl|rfl|rfl
      · simp (disch := decide) only [z,d,b,a,v,u,stage,read_put_other,read_put,e.sp]
      all_goals
        simp (disch := decide) only [z,d,b,a,v,u,stage,read_put_other]
        exact f.restored _ (by decide)
    · exact final.stable.controls _ scratch
  · simp (disch := decide) only [z,d,b,a,v,u,stage,read_put_other,f.status]

end Quic.ShellClose.RISCV64
