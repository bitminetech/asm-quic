import Proofs.QuicShellReceiveRISCV64Save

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
variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {statusCode : Word} {k : Nat}

open Quic.ShellInit.RISCV64 (savedRegs)
open Quic.ShellAddress.RISCV64 (return_to_link)

open Quic.ShellInit.RISCV64 (ReadGrant)

theorem grantRead {key : Key} {initial : RAMMachine} {p off value : Address}
    (e : Loaded c l key initial) (f : Stable c initial s) (reg : regidx)
    (src : (rX_bits reg).run s = .ok p s)
    (g : ReadGrant s (p + off) value) (align : (p + off).toNat % 8 = 0) :
    (vmem_read reg off 8 (.Load .Data) false false false).run s =
      .ok (.Ok value) s := by
  obtain ⟨mapping, access, eq⟩ := g.access
  obtain ⟨bits,status,mp⟩ := g.mstatus
  obtain ⟨mode,trans⟩ := g.mode
  rw [← eq]
  exact registerWordRead reg src g.unmasked bits mode status mp
    ((f.controls .cur_privilege (by decide)).trans e.privilege) trans access align


structure Restoring (c : Layout) (p : Key) (s start t : RAMMachine) (statusCode : Word) (k : Nat) : Prop
    extends At c p s t 13 (180+2*k) where
  restored : ∀ reg ∈ savedRegs.take k, t.regs.get? reg = s.regs.get? reg
  status : t.regs.get? .x10 = some statusCode
  memory : t.mem = start.mem

def restoreEvent (p : Key) (i : Nat) :=
  cpu .receive .linuxRV p (180+2 * i) 2 (.frame .read (8 * i) 8)

set_option maxHeartbeats 3500000 in
theorem restoreTrace {start : RAMMachine} (e : Loaded c l p s)
    (f : Restoring c p s start t statusCode k) (bound : k < 13)
    (site : 180+2*k ∈ offsets) (rd : regidx) (imm : BitVec 12) (inst : instruction)
    (dec : DecodedAt c p t (180+2*k) 2 inst)
    (exec : executeSite inst = execute_LOAD imm (r 2) rd false 8)
    (offset : sign_extend (m := 64) imm = BitVec.ofNat 64 (8*k))
    (reg : Register) {value : RegisterType reg} (ini : s.regs.get? reg = some value)
    (write : ∀ u, (wX_bits rd (spill s k)).run u = .ok () (put u reg value))
    (nn : .nextPC ≠ reg) (ns : .x2 ≠ reg) (nx : .x10 ≠ reg)
    (order : savedRegs.take (k+1) = savedRegs.take k ++ [reg]) :
    ∃ u, Segment (engine c p env) p.ret t [restoreEvent p k] u ∧
      Restoring c p s start u statusCode (k+1) := by
  let off := 180+2*k
  let u := stage p t off 2
  let v := put u reg value
  have fu := f.toSaved.nextPC off 2
  have fv : Saved c p s v 13 := fu.restore reg ini
  have hsp : u.regs.get? .x2 = some (p.frame .receive .linuxRV) :=
    (read_put_other _ .nextPC .x2 _ (by decide)).trans f.sp
  have seen := e.restore u fu.stable (8*k) (by omega) (by omega) _ (fu.saved k bound)
  have effect : (executeSite inst).run u = .ok (.Retire_Success ()) v := by
    rw [exec]
    refine executeLoad _ _ _ _ _ _ ?_ (write u)
    rw [offset]
    exact grantRead e fu.stable _ (read2 _ _ hsp) seen (alignedOffset _ _ (stackAlign e.geometry) (by omega))
  have npc : v.regs.get? .nextPC = some (plus p.entry (off+2)) :=
    (read_put_other _ _ _ _ nn).trans (read_put _ _ _)
  have obs : observe .receive p t = some ⟨plus p.entry off,2,[(.read,plus (p.frame .receive .linuxRV) (8*k),8)]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt p.entry (180+2*k) (by omega)]
    have choices : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
        k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
    rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold observeAt <;> simp only [f.sp] <;> rfl
  refine ⟨_,cpuStep e site f.pc (by simp [traps];omega) obs
    (retireAt e f.stable f.pc site dec effect npc) (.nil _),
    ⟨⟨fv.putReg .PC _ (by decide),?_,?_⟩,?_,?_,f.memory⟩⟩
  · rw [show 180+2*(k+1) = off+2 by unfold off;omega]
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
  [cpu .receive .linuxRV p 206 2 .none,cpu .receive .linuxRV p 208 2 .none]

theorem release {start : RAMMachine} (e : Loaded c l p s)
    (f : Restoring c p s start t statusCode 13) :
    ∃ u, Segment (engine c p env) p.ret t (returnTrace p) u ∧ Saved c p s u 13 ∧
      u.regs.get? .PC = some p.ret ∧ ABI s u ∧ u.regs.get? .x10 = some statusCode ∧ u.mem = start.mem := by
  let u := stage p t 206 2
  let v := put u .x2 p.sp
  have fu := f.toSaved.nextPC 206 2
  have fv : Saved c p s v 13 := fu.putReg .x2 _ (by decide)
  have sp : u.regs.get? .x2 = some (p.frame .receive .linuxRV) :=
    (read_put_other _ .nextPC .x2 _ (by decide)).trans f.sp
  have effect : (executeSite (.C_ADDI16SP 10)).run u = .ok (.Retire_Success ()) v := by
    change (execute_ITYPE 160 (r 2) (r 2) .ADDI).run u = _
    refine add_immediate _ _ _ _ (read2 _ _ sp) ?_
    change (wX_bits (r 2) (p.sp - 160 + 160)).run u = _
    rw [BitVec.sub_add_cancel]
    exact write2 _ _
  have dec : DecodedAt c p t 206 2 (.C_ADDI16SP 10) :=
    .compressed _ (by decide) (decode_610d _ (zca e f.stable))
  have obs : observe .receive p t = some ⟨plus p.entry 206,2,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 206 (by decide)]
    rfl
  have npc : v.regs.get? .nextPC = some (plus p.entry 208) :=
    (read_put_other _ .x2 .nextPC _ (by decide)).trans (read_put _ _ _)
  let a := put v .PC (plus p.entry 208)
  let b := stage p a 208 2
  let d := put b .nextPC p.ret
  have fa : Saved c p s a 13 := fv.putReg .PC _ (by decide)
  have fb := fa.nextPC 208 2
  have fd : Saved c p s d 13 := fb.putReg .nextPC _ (by decide)
  have pc : a.regs.get? .PC = some (plus p.entry 208) := read_put _ _ _
  have link : b.regs.get? .x1 = some p.ret := by
    simp (disch := decide) only [b,a,v,u,stage,read_put_other]
    exact (f.restored .x1 (by decide)).trans e.ret
  have jump : (executeSite (.C_JR (r 1))).run b = .ok (.Retire_Success ()) d :=
    return_to_link b p.ret (plus p.entry 210) link
      (read_put _ _ _) e.retAligned (zca e fb.stable) (noLanding e fb.stable)
  have jd : DecodedAt c p a 208 2 (.C_JR (r 1)) :=
    .compressed _ (by decide) (Quic.ShellInit.RISCV64.decode78 _ (zca e fa.stable))
  have obs' : observe .receive p a = some ⟨plus p.entry 208,2,[]⟩ := by
    simp only [observe,pc,Bind.bind,Option.bind,offsetAt _ 208 (by decide)]
    rfl
  let z := put d .PC p.ret
  have final : Saved c p s z 13 := fd.putReg .PC _ (by decide)
  refine ⟨z,cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) dec effect npc)
    (cpuStep e (by decide) pc (by decide) obs'
      (retireAt e fa.stable pc (by decide) jd jump (read_put _ _ _)) (.nil _)),
    final,read_put _ _ _,⟨(read_put _ _ _).trans e.ret.symm,?_⟩,?_,f.memory⟩
  · intro q h
    by_cases scratch : q ∈ mutableRegs
    · simp only [mutableRegs,List.mem_cons,List.not_mem_nil,or_false,not_or] at scratch h
      have choices : q = .x2 ∨ q = .x9 ∨ q = .x18 ∨ q = .x19 ∨ q = .x20 ∨ q = .x21 ∨ q = .x22 := by
        grind
      rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · simp (disch := decide) only [z,d,b,a,v,u,stage,read_put_other,read_put,e.sp]
      all_goals
        simp (disch := decide) only [z,d,b,a,v,u,stage,read_put_other]
        exact f.restored _ (by decide)
    · exact final.stable.controls _ scratch
  · simp (disch := decide) only [z,d,b,a,v,u,stage,read_put_other,f.status]

end Quic.ShellUDP.Receive.RISCV64.ReceiveProof
