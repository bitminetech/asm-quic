import Expected.QuicShellInitX86_64

namespace Quic.ShellInit.X86_64

open X86
open Quic.ShellSockaddr (Address TraceEvent Within OS)
open Registered hiding Operand

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

private def operand (base : GPR) (off : Int := 0) : Operand :=
  .mem { base := some base, disp := off }

private theorem step_imm (s : Cpu) (size : Size) (p : GPR) (off : Int) (v : Address) (n : Nat)
    (live : s.ms = none) :
    step ⟨.mov size (operand p off) (.imm v), n⟩ s =
      { s with
        mem := s.mem.writeSize size (s.regs.get p + (↑off : Address))
          (Value.trunc size v), rip := s.rip + BitVec.ofNat 64 n } := by
  simp [operand, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset]

private theorem step_branch (s : Cpu) (d : Address) (live : s.ms = none)
    (target : canonical (s.rip + 2 + d) = true) :
    step ⟨.jcc .b d, 2⟩ s =
      { s with rip := if s.flags.cf then s.rip + 2 + d else s.rip + 2 } := by
  change canonical (s.rip + 2#64 + d) = true at target
  cases z : s.flags.cf <;> simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked, Cc.eval, target, Cpu.setRip, z]

private theorem step_ret (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ⟨.ret, 1⟩ s =
      {s with regs := {s.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.readMem,
    Regs.get, Regs.set, target, Value.writeView]

private theorem writeN_frame (m : Mem) (base address value : Address) (n : Nat)
    (outside : ¬ Within base n address) : (m.writeN base value n).read address = m.read address := by
  induction n generalizing m base value with
  | zero => rfl
  | succ n ih =>
    have h0 : address ≠ base := by
      intro h
      apply outside
      exact ⟨0, by omega, h.trans (BitVec.add_zero _).symm⟩
    have ht : ¬ Within (base + 1) n address := by
      rintro ⟨i, hi, h⟩
      apply outside
      refine ⟨1+i, by omega, h.trans ?_⟩
      rw [BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    simp only [Mem.writeN]
    rw [ih _ _ _ ht, Mem.read_write_ne _ _ _ _ h0]

private theorem addOffset (base : Address) (a b : Nat) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a+b) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

private theorem offset_eq {p : Address} {i j : Nat} (hi : i < 2^64) (hj : j < 2^64)
    (h : p + BitVec.ofNat 64 i = p + BitVec.ofNat 64 j) : i = j := by
  have eq := congrArg (fun x : Address => x-p) h
  simp only [BitVec.add_comm p, BitVec.add_sub_cancel] at eq
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using congrArg BitVec.toNat eq

private theorem writeN_at (m : Mem) (p v : Address) {n i : Nat} (fit : n ≤ 2^64) (hi : i < n) :
    (m.writeN p v n).read (p + BitVec.ofNat 64 i) =
      (v >>> (8*i)).setWidth 8 := by
  induction n generalizing m p v i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [Mem.writeN, Nat.mul_zero, BitVec.ushiftRight_zero]
      rw [BitVec.add_zero]
      change ((m.write p (v.setWidth 8)).writeN (p+1#64) (v >>> 8) n).read p = v.setWidth 8
      rw [writeN_frame]
      · exact Mem.read_write_same _ _ _
      · rintro ⟨j, hj, eq⟩
        have a : p + BitVec.ofNat 64 0 = p + BitVec.ofNat 64 (1+j) := by
          calc
            _ = p := BitVec.add_zero _
            _ = p+1#64+BitVec.ofNat 64 j := eq
            _ = _ := addOffset p 1 j
        have no := offset_eq (by omega : 0 < 2^64) (by omega : 1+j < 2^64) a
        omega
    | succ i =>
      simp only [Mem.writeN]
      rw [show p + BitVec.ofNat 64 (i+1) = p+1#64+BitVec.ofNat 64 i by
        rw [Nat.add_comm, BitVec.ofNat_add, BitVec.add_assoc]]
      have point := ih (m.write p (v.setWidth 8)) (p+1#64) (v >>> 8) (i := i) (by omega) (by omega)
      change ((m.write p (v.setWidth 8)).writeN (p+1#64) (v >>> 8) n).read
        (p+1#64+BitVec.ofNat 64 i) = _
      rw [point]
      have hshift : (v >>> 8) >>> (8*i) = v >>> (8*(i+1)) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ushiftRight, Nat.shiftRight_add, Nat.mul_succ, Nat.add_comm]
      rw [hshift]


private def Safe (s : Cpu) (extent : Nat) (m : Mem) :=
  ∀ p, (required ≤ extent → ¬ Count s.regs.rdi p) → m.read p = s.mem.read p

private theorem countInside {extent} {s : Cpu}
    (ok : required ≤ extent) (p : Address) (hit : Count s.regs.rdi p) :
    Within s.regs.rdi extent p := by
  rcases hit with ⟨i,lt,rfl⟩
  unfold required at ok
  refine ⟨8+i,by omega,?_⟩
  rw [BitVec.ofNat_add, BitVec.add_assoc]
  rfl

private theorem memory_image {os base extent s m} (e : Entry os base extent s)
    (h : Safe s extent m) : image os base m = bytes os := by
  rw [← e.image]
  unfold image
  apply List.map_congr_left
  intro i hi
  rw [h _ (fun ok hit => e.geometry.codeCtx _ (countInside ok _ hit)
    ⟨i, List.mem_range.mp hi, rfl⟩)]

private theorem fetchedAt {os base extent s t u v trace i event}
    (entry : Entry os base extent s) (offset : Nat) (bound : offset < (bytes os).length)
    (frame : Safe s extent t.mem) (live : t.ms = none) (pc : t.rip = base + BitVec.ofNat 64 offset)
    (decodes : decode ((bytes os).drop offset) = some i) (seen : observe t i = event)
    (exec : step i t = u) (next : Fetched os base u trace v) :
    Fetched os base t (event :: trace) v := by
  rw [← seen]
  apply Fetched.next live
  · have small : offset < 2^64 := by
      cases os <;> simp [bytes] at bound <;> omega
    unfold fetch
    rw [memory_image entry frame, pc, BitVec.add_comm, BitVec.add_sub_cancel,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    exact decodes
  · rw [exec]
    exact next


private theorem mov (s : Cpu) (live : s.ms = none) (v : Address) (small : v = 0 ∨ v = 1) :
    step ⟨.mov .d (.reg .rax) (.imm v), 5⟩ s =
      {s with regs := {s.regs with rax := v}, rip := s.rip + 5} := by
  rcases small with rfl | rfl <;>
    simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Value.trunc, Value.writeView,
      Size.mask]

private theorem cmp (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .cmp .q (operand .rdi) (.imm 176), 7⟩ s =
      {s with flags := Flags.sub .q (s.mem.readSize .q s.regs.rdi) 176 s.flags, rip := s.rip + 7} := by
  have allOnes (v : Address) : v &&& 18446744073709551615 = v := BitVec.and_allOnes
  simp [operand, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask, allOnes, show ((0 : Int) : Address) = 0#64 from rfl]

private theorem carry (a b : Address) (f : Flags) :
    (Flags.sub .q a b f).cf = decide (a.toNat < b.toNat) := by
  have masked (x : Address) : x.toNat &&& 18446744073709551615 = x.toNat := by
    change x.toNat &&& (2 ^ 64 - 1) = x.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.isLt]
  simp [Flags.sub, Flags.subCF, Flags.fromResult, Value.uval, Size.mask, masked]

def trace (base : Address) (s : Cpu) (short : Bool) : List TraceEvent :=
  [(base,none,none), (base+5,some (s.regs.rdi,8),none), (base+12,none,none)] ++
  (if short then [] else [(base+14,none,some (s.regs.rdi+8,8)), (base+22,none,none)]) ++
  [(base+27,some (s.regs.rsp,8),none)]

theorem verified {os base extent s} (e : Entry os base extent s) :
    ∃ t, Fetched os base s (trace base s (decide (extent < required))) t ∧
      t.regs.rax = result extent ∧ Written extent s.regs.rdi t.mem.read ∧
      Frame extent s.regs.rdi s.regs.rsp 0 s.mem.read t.mem.read ∧ NormalReturn s t := by
  let f := Flags.sub .q (s.mem.readSize .q s.regs.rdi) 176 s.flags
  let s5 : Cpu := {s with regs := {s.regs with rax := 1}, rip := base+5}
  let s12 : Cpu := {s5 with flags := f, rip := base+12}
  let s14 : Cpu := {s12 with rip := base+14}
  let m := s.mem.writeSize .q (s.regs.rdi+8) 0
  let s22 : Cpu := {s14 with mem := m, rip := base+22}
  let s27 : Cpu := {s22 with regs := {s.regs with rax := 0}, rip := base+27}
  let fail : Cpu := {s12 with rip := base+27}
  let finish (u : Cpu) : Cpu := {u with regs := {u.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp}
  have cf : f.cf = decide (extent < required) := by unfold f; rw [carry,e.size]; rfl
  have good : canonical (s12.rip + 2 + 13) = true := by
    apply e.canonicalCode
    exact ⟨27,by simp [bytes],by simp [s12,BitVec.add_assoc]⟩
  have original : Safe s extent s.mem := fun _ _ => rfl
  have first : step ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ s = s5 := by
    rw [mov s e.running 1 (by simp), e.pc]
  have second : step ⟨.bin .cmp .q (operand .rdi) (.imm 176), 7⟩ s5 = s12 := by
    rw [cmp s5 e.running]
    simp [s12,s5,f,BitVec.add_assoc]
  have into {t es} (tail : Fetched os base (if decide (extent < required) then fail else s14) es t) :
      Fetched os base s ((base,none,none) :: (base+5,some (s.regs.rdi,8),none) ::
        (base+12,none,none) :: es) t := by
    refine fetchedAt e 0 (by simp [bytes]) original e.running (by simp [e.pc])
      rfl (by simp [observe,e.pc]) first ?_
    refine fetchedAt e 5 (by simp [bytes]) original e.running rfl
      (i := ⟨.bin .cmp .q (operand .rdi) (.imm 176),7⟩) rfl
      (by simp [observe,operand,Ea.addr,Ea.offset,Regs.get,s5] <;> rfl) second ?_
    refine fetchedAt e 12 (by simp [bytes]) original e.running rfl
      (i := ⟨.jcc .b 13,2⟩) rfl rfl ?_ tail
    rw [step_branch s12 _ e.running good]
    change {s12 with rip := if f.cf then _ else _} = _
    rw [cf]
    cases flag : decide (extent < required) <;> simp [s14,s12,fail,BitVec.add_assoc]
  by_cases short : extent < required
  · refine ⟨finish fail, ?_, by simp [result,short,finish,fail,s12,s5], ?_, ?_, ?_⟩
    · simp only [trace,decide_eq_true short,ite_true,List.append_nil,List.cons_append,List.nil_append]
      apply into
      rw [if_pos (decide_eq_true short)]
      exact fetchedAt e 27 (by simp [bytes]) original e.running rfl rfl rfl
        (step_ret fail e.running e.returnAddress) (.done _)
    · intro h; omega
    · exact fun _ _ _ => rfl
    · exact ⟨rfl,rfl,e.running,rfl⟩
  have ok := Nat.le_of_not_lt short
  have safe : Safe s extent m := fun p h => writeN_frame _ _ p _ 8 (h ok)
  have ret : m.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    apply Mem.readN_congr
    intro i hi
    exact safe _ (fun enough hit => e.geometry.separate _ (countInside enough _ hit) ⟨i,hi,rfl⟩)
  refine ⟨finish s27, ?_, by simp [result,short,finish,s27], ?_, fun p _ h => safe p h, ?_⟩
  · simp only [trace,decide_eq_false short,Bool.false_eq_true,ite_false,List.cons_append,List.nil_append]
    apply into
    simp only [decide_eq_false short,Bool.false_eq_true,ite_false]
    refine fetchedAt e 14 (by simp [bytes]) original e.running rfl
      (i := ⟨.mov .q (operand .rdi 8) (.imm 0),8⟩) rfl ?_ (u := s22) ?_ ?_
    · simp [s14,s12,s5,observe,operand,Ea.addr,Ea.offset,Regs.get] <;> rfl
    · rw [step_imm s14 .q .rdi 8 0 8 e.running]
      simp [s22,s14,s12,s5,m,Regs.get,Value.trunc,BitVec.add_assoc] <;> rfl
    refine fetchedAt e 22 (by simp [bytes]) safe e.running rfl
      (i := ⟨.mov .d (.reg .rax) (.imm 0),5⟩) rfl rfl (u := s27) ?_ ?_
    · rw [mov s22 e.running 0 (by simp)]
      simp [s27,s22,s14,s12,s5,BitVec.add_assoc]
    refine fetchedAt e 27 (by simp [bytes]) safe e.running rfl
      (i := ⟨.ret,1⟩) rfl rfl (u := finish s27) ?_ (.done _)
    have canon : canonical (m.readSize .q s.regs.rsp) = true := ret.symm ▸ e.returnAddress
    rw [step_ret s27 e.running canon]
    simp [finish,s27,s22,s14,s12,s5,ret]
  · intro _ i
    change (s.mem.writeN (s.regs.rdi+8) 0 8).read _ = _
    rw [writeN_at _ _ _ (by decide) i.isLt]
    simp
  · exact ⟨rfl,rfl,e.running,rfl⟩

#print axioms verified
end Quic.ShellInit.X86_64
