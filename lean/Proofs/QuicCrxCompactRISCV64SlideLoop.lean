import Proofs.QuicCrxCompactRISCV64SlidePair

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def slideTrace (b space : Word) (i : Nat) : Nat → List Observation
  | 0 => [plain b 260]
  | n+1 => plain b 260 :: (pairTrace b (slotAt space i) (slotAt space (i+1)) ++
      ([plain b 280,plain b 284,plain b 288] ++ slideTrace b space (i+1) n))

theorem slideLoop (entry : Entered machine l s) (i n : Nat) (bound : i+n < 4)
    (c : Cursor l s 260) (h : Sliding c i n) :
    ∃ t : Cursor l s 308, Executes l s (slideTrace l.actualEntry (key l s).space i n) c.cpu t.cpu ∧
      liveByte s t.cpu = slideRest (key l s).space n i (liveByte s c.cpu) := by
  induction n generalizing i c with
  | zero =>
    have test := c.branchAt entry (by decide +kernel) 308 (by decide) (some .a2) none 48 .BEQ
      (.inr (.inr (.inl rfl))) (by change l.actualEntry + 260#64 + 48#64 = l.actualEntry + 308#64;bv_omega)
      rfl 308 (by simp [srcValue,branchCond,h.counter])
    exact ⟨c.jump 308,test,rfl⟩
  | succ n ih =>
    have nz : G.a2.get c.cpu ≠ 0 := by
      rw [h.counter]
      intro z
      have ne := congrArg BitVec.toNat z
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at ne
      change n+1 = 0 at ne
      omega
    have test := c.branchAt entry (by decide +kernel) 308 (by decide) (some .a2) none 48 .BEQ
      (.inr (.inr (.inl rfl))) (by change l.actualEntry + 260#64 + 48#64 = l.actualEntry + 308#64;bv_omega)
      rfl 264 (by simp only [srcValue,branchCond,beq_iff_eq,nz,if_false])
    have ready : Sliding (c.jump 264) i (n+1) :=
      ⟨(c.jumpReg _ _).trans h.pointer,(c.jumpReg _ _).trans h.counter⟩
    obtain ⟨d,body,hd,changed⟩ := slideBody entry _ ready (by omega)
    obtain ⟨e,step,he,same⟩ := slideAdvance entry d hd
    obtain ⟨t,rest,result⟩ := ih (i+1) (by omega) e he
    rw [same,changed,Cursor.liveJump] at result
    exact ⟨t,chainAppend test (chainAppend body (chainAppend step rest)),result⟩

theorem slideTraceLen (b space : Word) (i n : Nat) : (slideTrace b space i n).length = 1+8*n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [slideTrace,List.length_cons,List.length_append,List.length_append,ih]
    change 4 + (3 + (1+8*n)) + 1 = _
    omega

theorem slideSafe (entry : Entered machine l s) (ctx : Changes l s last)
    (i n : Nat) (limit : i+n < (countWord l s).toNat) :
    ∀ o ∈ slideTrace l.actualEntry (key l s).space i n,
      Safe .linuxRV machine.image (machine.byte s) (key l s) o := by
  induction n generalizing i with
  | zero =>
    intro o mem
    simp [slideTrace] at mem
    subst o
    exact idleSafe entry 260 (by decide +kernel)
  | succ n ih =>
    intro o mem
    rw [slideTrace] at mem
    have inside : i+1 < (countWord l s).toNat := by omega
    have earlier : i < (countWord l s).toNat := by omega
    rcases List.mem_cons.mp mem with rfl | tail
    · exact idleSafe entry 260 (by decide +kernel)
    rcases List.mem_append.mp tail with one | rest
    · simp only [pairTrace,List.mem_cons,List.not_mem_nil,or_false] at one
      rcases one with rfl | rfl | rfl | rfl
      · simpa only [slot,offsetZero] using
          slotReadSafe entry ctx.small _ inside 0 (by decide) 264 (by decide +kernel)
      · exact slotReadSafe entry ctx.small _ inside 8 (by decide) 268 (by decide +kernel)
      · simpa only [slot,offsetZero] using
          slotWriteSafe entry ctx _ earlier 0 (by decide) 272 (by decide +kernel)
      · exact slotWriteSafe entry ctx _ earlier 8 (by decide) 276 (by decide +kernel)
    · rcases List.mem_append.mp rest with advance | later
      · simp at advance
        rcases advance with rfl | rfl | rfl
        · exact idleSafe entry 280 (by decide +kernel)
        · exact idleSafe entry 284 (by decide +kernel)
        · exact idleSafe entry 288 (by decide +kernel)
      · exact ih (i+1) (by omega) _ later

end Quic.CrxCompact.RISCV64
