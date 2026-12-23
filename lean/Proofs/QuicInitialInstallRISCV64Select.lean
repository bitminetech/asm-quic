import Proofs.QuicInitialInstallRISCV64Stage
noncomputable section
namespace Quic.InitialInstall.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialInstall.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


open Quic.HkdfExtract (plus)

open Quic.InstallKeys (Direction)
open Quic.InstallKeys.RISCV64 (wordRead)
variable {d : Direction} {done : List UInt8}


def initialLog (base : Address) (s : RAMMachine) :=
  [quiet base 36,touch base 40 false (conn s+16) 8,quiet base 44,quiet base 48]

def selectedRole (p : Placement) (base : Address) (s : RAMMachine) :=
  role (pointers base s) (view p s).byteAt

theorem reg9 (h : HasWord t 9 v) : reg t .x9 = v := by
  change t.regs.get? .x9 = some v at h
  simp [reg,h]

theorem initial (e : Entry p base s perm) (h : Ready p base s t) :
    ∃ u, Path base t (initialLog base s) u ∧ At p base s u 52 ∧ Held p base s u [] ∧
      HasWord u 5 (selectedRole p base s) := by
  obtain ⟨p36,a40⟩ := h.pos.addi e h.connPtr (.inr (valid 9 (by decide))) 18 (valid 18 (by decide)) 344 site36
  have ptr := carried a40 h.connPtr (by decide)
  obtain ⟨p40,a44⟩ := a40.load8 e ptr (.inr (valid 9 (by decide))) 5 (valid 5 (by decide)) 16 site40
    (d:=conn s+16) rfl (.inr ⟨rfl,rfl⟩) (by have := e.connAligned;simp [BitVec.toNat_add];omega)
  have obs (u : RAMMachine) (hp : HasWord u 9 (conn s)) :
      observe (offset base 40) 40 u = touch base 40 false (conn s+16) 8 := by
    rw [← reg9 hp];rfl
  rw [obs _ ptr] at p40
  have r : mappedBytes (view p t) (conn s+16) 8 = selectedRole p base s := by
    rw [wordRead];exact h.data.progress.roleEq e.buffers (by decide)
  have val := written a44 (by decide)
  change HasWord _ 5 (mappedBytes (view p t) (conn s+16) 8) at val
  rw [r] at val
  have sp := carried a44 (carried a40 h.sp (by decide)) (by decide)
  obtain ⟨p44,a48⟩ := a44.addi e sp (.inr (valid 2 (by decide))) 19 (valid 19 (by decide)) 112 site44
  have sp2 := carried a48 sp (by decide)
  obtain ⟨p48,a52⟩ := a48.addi e sp2 (.inr (valid 2 (by decide))) 20 (valid 20 (by decide)) 160 site48
  refine ⟨_,p36.trans (p40.trans (p44.trans p48)),a52,⟨h.data,carried a52 sp2 (by decide),?_,h.slots,?_,?_,written a52 (by decide)⟩,?_⟩
  · exact carried a52 (carried a48 (carried a44 ptr (by decide)) (by decide)) (by decide)
  · exact carried a52 (carried a48 (carried a44 (written a40 (by decide)) (by decide)) (by decide)) (by decide)
  · exact carried a52 (written a48 (by decide)) (by decide)
  · exact carried a52 (carried a48 val (by decide)) (by decide)

theorem reread (e : Entry p base s perm) (a : At p base s t 138) (h : Held p base s t done)
    (len : done.length ≤ 96) :
    ∃ u, Path base t [touch base 138 false (conn s+16) 8] u ∧ At p base s u 142 ∧ Held p base s u done ∧
      HasWord u 5 (selectedRole p base s) := by
  obtain ⟨path,pos⟩ := a.load8 e h.connPtr (.inr (valid 9 (by decide))) 5 (valid 5 (by decide)) 16 site138
    (d:=conn s+16) rfl (.inr ⟨rfl,rfl⟩) (by have := e.connAligned;simp [BitVec.toNat_add];omega)
  have obs : observe (offset base 138) 138 t = touch base 138 false (conn s+16) 8 := by
    rw [← reg9 h.connPtr];rfl
  rw [obs] at path
  refine ⟨_,path,pos,heldSet pos h (by decide),?_⟩
  have r : mappedBytes (view p t) (conn s+16) 8 = selectedRole p base s := by
    rw [wordRead];exact h.data.progress.roleEq e.buffers len
  rw [← r];exact written pos (by decide)

def rxChooseLog (p : Placement) (base : Address) (s : RAMMachine) :=
  [quiet base 52,quiet base 54] ++ (if selectedRole p base s = 0 then [quiet base 58] else []) ++
    [quiet base 60,quiet base 64]

theorem rxChoose (e : Entry p base s perm) (pos : At p base s t 52) (h : Held p base s t done)
    (val : HasWord t 5 (selectedRole p base s)) :
    ∃ u, Path base t (rxChooseLog p base s) u ∧ Setup p base s u done .rx 68 := by
  obtain ⟨p52,a54⟩ := pos.addReg e (zero _) h.client (.inl rfl) (.inr (valid 19 (by decide)))
    11 (valid 11 (by decide)) site52
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p52 a54
  have h54 := heldSet a54 h (by decide)
  obtain ⟨p54,a58⟩ := a54.branch e (carried a54 val (by decide)) (.inr (valid 5 (by decide)))
    (zero _) (.inl rfl) .ne 6 site54 (dest:=60) (by simp only [offset,sign_extend,BitVec.add_assoc] <;> rfl) (by decide)
  have middle : ∃ u, Path base t ([quiet base 52,quiet base 54] ++
      if selectedRole p base s = 0 then [quiet base 58] else []) u ∧ At p base s u 60 ∧
      Held p base s u done ∧ HasWord u 11 (source p base s .rx) := by
    by_cases test : selectedRole p base s = 0
    · simp only [Quic.HeapFree.RISCV64.Condition.holds,ne_eq,test,not_true_eq_false,decide_false,if_false] at p54 a58
      obtain ⟨p58,a60⟩ := a58.addReg e (zero _) h54.skip.server (.inl rfl)
        (.inr (valid 20 (by decide))) 11 (valid 11 (by decide)) site58
      rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p58 a60
      rw [if_pos test]
      refine ⟨_,p52.trans (p54.trans p58),a60,heldSet a60 h54.skip (by decide),?_⟩
      have eq : source p base s .rx = offset (stack s) 160 := by
        unfold selectedRole at test
        simp only [source,fromKey,side,Quic.InstallKeys.choose,if_pos test,Quic.InitialDerive.Side.start,← stackAt,offset,atByte,BitVec.add_assoc] <;> rfl
      rw [eq];exact written a60 (by decide)
    · simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true test,if_true] at p54 a58
      rw [if_neg test]
      refine ⟨_,p52.trans p54,a58,h54.jump,?_⟩
      have eq : source p base s .rx = offset (stack s) 112 := by
        unfold selectedRole at test
        simp only [source,fromKey,side,Quic.InstallKeys.choose,if_neg test,Quic.InitialDerive.Side.start,← stackAt,offset,atByte,BitVec.add_assoc] <;> rfl
      rw [eq];exact (written a54 (by decide)).jump
  obtain ⟨u,pre,a60,h60,src⟩ := middle
  obtain ⟨p60,a64⟩ := a60.addi e h60.space (.inr (valid 18 (by decide))) 10 (valid 10 (by decide)) 272 site60
  obtain ⟨p64,a68⟩ := a64.addi e (zero _) (.inl rfl) 12 (valid 12 (by decide)) 48 site64
  exact ⟨_,pre.trans (p60.trans p64),a68,heldSet a68 (heldSet a64 h60 (by decide)) (by decide),
    carried a68 (written a64 (by decide)) (by decide),carried a68 (carried a64 src (by decide)) (by decide),
    written a68 (by decide)⟩

def txChooseLog (p : Placement) (base : Address) (s : RAMMachine) :=
  [quiet base 142,quiet base 144] ++ (if selectedRole p base s = 0 then [quiet base 148] else []) ++
    [quiet base 150,quiet base 154]

theorem txChoose (e : Entry p base s perm) (pos : At p base s t 142) (h : Held p base s t done)
    (val : HasWord t 5 (selectedRole p base s)) :
    ∃ u, Path base t (txChooseLog p base s) u ∧ Setup p base s u done .tx 158 := by
  obtain ⟨p142,a144⟩ := pos.addReg e (zero _) h.server (.inl rfl) (.inr (valid 20 (by decide)))
    11 (valid 11 (by decide)) site142
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p142 a144
  have h144 := heldSet a144 h (by decide)
  obtain ⟨p144,a148⟩ := a144.branch e (carried a144 val (by decide)) (.inr (valid 5 (by decide)))
    (zero _) (.inl rfl) .ne 6 site144 (dest:=150) (by simp only [offset,sign_extend,BitVec.add_assoc] <;> rfl) (by decide)
  have middle : ∃ u, Path base t ([quiet base 142,quiet base 144] ++
      if selectedRole p base s = 0 then [quiet base 148] else []) u ∧ At p base s u 150 ∧
      Held p base s u done ∧ HasWord u 11 (source p base s .tx) := by
    by_cases test : selectedRole p base s = 0
    · simp only [Quic.HeapFree.RISCV64.Condition.holds,ne_eq,test,not_true_eq_false,decide_false,if_false] at p144 a148
      obtain ⟨p148,a150⟩ := a148.addReg e (zero _) h144.skip.client (.inl rfl)
        (.inr (valid 19 (by decide))) 11 (valid 11 (by decide)) site148
      rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p148 a150
      rw [if_pos test]
      refine ⟨_,p142.trans (p144.trans p148),a150,heldSet a150 h144.skip (by decide),?_⟩
      have eq : source p base s .tx = offset (stack s) 112 := by
        unfold selectedRole at test
        simp only [source,fromKey,side,Quic.InstallKeys.choose,if_pos test,Quic.InitialDerive.Side.start,← stackAt,offset,atByte,BitVec.add_assoc] <;> rfl
      rw [eq];exact written a150 (by decide)
    · simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true test,if_true] at p144 a148
      rw [if_neg test]
      refine ⟨_,p142.trans p144,a148,h144.jump,?_⟩
      have eq : source p base s .tx = offset (stack s) 160 := by
        unfold selectedRole at test
        simp only [source,fromKey,side,Quic.InstallKeys.choose,if_neg test,Quic.InitialDerive.Side.start,← stackAt,offset,atByte,BitVec.add_assoc] <;> rfl
      rw [eq];exact (written a144 (by decide)).jump
  obtain ⟨u,pre,a150,h150,src⟩ := middle
  obtain ⟨p150,a154⟩ := a150.addi e h150.space (.inr (valid 18 (by decide))) 10 (valid 10 (by decide)) 320 site150
  obtain ⟨p154,a158⟩ := a154.addi e (zero _) (.inl rfl) 12 (valid 12 (by decide)) 48 site154
  exact ⟨_,pre.trans (p150.trans p154),a158,heldSet a158 (heldSet a154 h150 (by decide)) (by decide),
    carried a158 (written a154 (by decide)) (by decide),carried a158 (carried a154 src (by decide)) (by decide),
    written a158 (by decide)⟩
end Quic.InitialInstall.RISCV64
