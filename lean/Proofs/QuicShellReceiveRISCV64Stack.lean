import Proofs.QuicShellReceiveRISCV64Saved

noncomputable section
namespace Quic.ShellUDP.Receive.RISCV64.ReceiveProof
open Quic.ShellSockaddr (OS)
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

variable {env : ShellReceive.Replies}
variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {k : Nat}


theorem offsetAt (b : Address) (off : Nat) (fit : off < 2^64) :
    (plus b off - b).toNat = off := Quic.ShellInit.RISCV64.offsetAt _ _ fit

structure Saving (c : Layout) (p : Key) (s t : RAMMachine) (k : Nat) : Prop
    extends At c p s t k (2+2*k) where
  regs : ∀ r ∉ [Register.PC,.nextPC,.x2], t.regs.get? r = s.regs.get? r
  outside : ∀ x, ¬ c.frame.Contains x → t.mem[x.toNat]? = s.mem[x.toNat]?

theorem allocate (e : Loaded c l p s) :
    ∃ t, Segment (engine c p env) p.ret s [cpu .receive .linuxRV p 0 2 .none] t ∧ Saving c p s t 0 := by
  have init : Saved c p s s 0 :=
    ⟨stableStart _ _,fun i hi => by omega,fun _ _ => rfl⟩
  let a := plus p.entry 2
  let u := put s .nextPC a
  let v := put u .x2 (p.frame .receive .linuxRV)
  have fu : Saved c p s u 0 := init.putReg _ _ (by decide)
  have fv : Saved c p s v 0 := fu.putReg _ _ (by decide)
  have sp : u.regs.get? .x2 = some p.sp :=
    (read_put_other _ .nextPC .x2 _ (by decide)).trans e.sp
  have effect : (executeSite (.C_ADDI16SP (-10))).run u = .ok (.Retire_Success ()) v := by
    change (execute_ITYPE (-160) (r 2) (r 2) .ADDI).run u = _
    refine add_immediate _ _ _ _ (read2 _ _ sp) ?_
    change (wX_bits (r 2) (p.sp + (-160 : Address))).run u = _
    rw [← BitVec.sub_eq_add_neg]
    exact write2 _ _
  have pc : s.regs.get? .PC = some (plus p.entry 0) := by simpa [plus] using e.pc
  have dec : DecodedAt c p s 0 2 (.C_ADDI16SP (-10)) :=
    .compressed _ (by decide) (decode_7135 _ (zca e init.stable))
  have obs : observe .receive p s = some ⟨plus p.entry 0,2,[]⟩ := by
    simp only [observe,pc,Bind.bind,Option.bind,offsetAt _ 0 (by decide)]
    rfl
  have npc : v.regs.get? .nextPC = some a :=
    (read_put_other _ .x2 .nextPC _ (by decide)).trans (read_put _ _ _)
  refine ⟨put v .PC a,cpuStep e (by decide) pc (by decide) obs
    (retireAt e init.stable pc (by decide) dec effect npc) (.nil _),
    ⟨⟨fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩,?_,fun _ _ => rfl⟩⟩
  · exact (read_put_other _ .PC .x2 _ (by decide)).trans (read_put _ _ _)
  · intro q out
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at out
    exact (read_put_other v .PC q a out.1).trans ((read_put_other u .x2 q _ out.2.2).trans
      (read_put_other s .nextPC q a out.2.1))

def saveStep (c : Layout) (p : Key) (s t : RAMMachine) (i : Nat) :=
  let pc := plus p.entry (2+2 * i+2)
  put (patchWord (put t .nextPC pc) (phys c i) (spill s i)) .PC pc

def saveEvent (p : Key) (i : Nat) :=
  cpu .receive .linuxRV p (2+2 * i) 2 (.frame .write (8 * i) 8)

theorem saveTrace (e : Loaded c l p s) (f : Saving c p s t k) (bound : k < 13)
    (site : 2 + 2*k ∈ offsets) (reg : regidx) (imm : BitVec 12) (inst : instruction)
    (dec : DecodedAt c p t (2 + 2*k) 2 inst)
    (exec : executeSite inst = execute_STORE imm reg (r 2) 8)
    (offset : sign_extend (m := 64) imm = BitVec.ofNat 64 (8*k))
    (source : (rX_bits reg).run (stage p t (2 + 2*k) 2) =
      .ok (spill s k) (stage p t (2 + 2*k) 2)) :
    Segment (engine c p env) p.ret t [saveEvent p k] (saveStep c p s t k) ∧
    Saving c p s (saveStep c p s t k) (k+1) := by
  let off := 2 + 2*k
  let u := stage p t off 2
  let v := patchWord u (phys c k) (spill s k)
  have fu := f.toSaved.nextPC off 2
  have fv : Saved c p s v (k+1) := Saved.push e fu bound
  have hsp : u.regs.get? .x2 = some (p.frame .receive .linuxRV) :=
    (read_put_other _ .nextPC .x2 _ (by decide)).trans f.sp
  have grant := e.save u fu.stable (8*k) (by omega) (by omega)
  have effect : (executeSite inst).run u = .ok (.Retire_Success ()) v := by
    rw [exec]
    exact run_store_word reg imm grant (alignedOffset _ _ (stackAlign e.geometry) (by omega))
      _ (read2 _ _ hsp) (by rw [offset];rfl) source
  have npc : v.regs.get? .nextPC = some (plus p.entry (off+2)) := by
    unfold v; rw [wordRegs]; exact read_put _ _ _
  have event : observe .receive p t = some ⟨plus p.entry off,2,[(.write,plus (p.frame .receive .linuxRV) (8*k),8)]⟩ := by
    have ph : t.regs.get? .PC = some (plus p.entry off) := f.pc
    unfold observe
    rw [ph]
    simp only [Bind.bind,Option.bind,offsetAt p.entry off (by unfold off;omega)]
    have choice : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
    rcases choice with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      unfold off observeAt <;> simp only [f.sp] <;> rfl
  refine ⟨cpuStep e site f.pc (by simp [traps];omega) event (retireAt e f.stable f.pc site dec effect npc)
    (.nil _),⟨⟨fv.putReg .PC _ (by decide),?_,?_⟩,?_,?_⟩⟩
  · rw [show 2 + 2*(k+1) = off+2 by unfold off;omega]
    exact read_put _ _ _
  · exact (read_put_other v .PC .x2 _ (by decide)).trans (by unfold v;rw [wordRegs];exact hsp)
  · intro q away
    have ok := f.regs q away
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at away
    rw [saveStep,read_put_other _ _ _ _ away.1,wordRegs,read_put_other _ _ _ _ away.2.1]
    exact ok
  · intro x away
    change (patchWord u (phys c k) (spill s k)).mem[x.toNat]? = _
    rw [patchWord_outside _ _ _ _ ?_]
    · exact f.outside x away
    intro j hj eq
    exact away ((BitVec.eq_of_toNat_eq eq).symm ▸ stackByte e k bound j hj)

end Quic.ShellUDP.Receive.RISCV64.ReceiveProof
