import Proofs.QuicCrxCompactRISCV64ShiftLoop
import Proofs.QuicCrxCompactRISCV64SlideLoop

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def rewriteTrace (b space take : Word) (n : Nat) (m : Bytes) :=
  shiftHeadTrace b space ++ (shiftTrace b space 0 n ++ (retireCheck b space ++
    if shouldRetire space (shiftedView space take n m)
    then retireTrace b space ++ slideTrace b space 0 n else []))

theorem rewriteRanges (entry : Entered machine l s) (c : Cursor l s 176) (h : Stable c)
    (size : (countWord l s).toNat = n+1) (bound : n < 4) :
    ∃ t : Cursor l s 308, Executes l s
      (rewriteTrace l.actualEntry (key l s).space (takenWord l s) n (liveByte s c.cpu)) c.cpu t.cpu ∧
      liveByte s t.cpu = rewriteView (key l s).space (takenWord l s) n (liveByte s c.cpu) := by
  let space := (key l s).space
  let take := takenWord l s
  let adjusted := shiftedView space take n (liveByte s c.cpu)
  obtain ⟨d,head,hd,initial⟩ := shiftHead entry c h
  rw [size] at hd
  obtain ⟨e,shift,stable,done⟩ := shiftLoop entry 0 n (by omega) d hd
  rw [initial] at done
  change liveByte s e.cpu = adjusted at done
  have check := checkRetire entry e stable
  have dest : retirePC l s (liveByte s e.cpu) = if shouldRetire space adjusted then 248 else 308 := by
    rw [retirePC,done]
  rw [dest] at check
  unfold rewriteTrace rewriteView
  dsimp only
  by_cases drop : shouldRetire space adjusted
  · rw [if_pos drop] at check
    obtain ⟨f,test,hf,same⟩ := check
    obtain ⟨g,dec,hg,newCount⟩ := retire entry f hf size
    obtain ⟨t,slide,final⟩ := slideLoop entry 0 n (by omega) g hg
    rw [newCount,same,done] at final
    change shouldRetire (key l s).space (shiftedView (key l s).space (takenWord l s) n (liveByte s c.cpu)) at drop
    rw [if_pos drop,if_pos drop]
    exact ⟨t,chainAppend head (chainAppend shift (chainAppend test (chainAppend dec slide))),final⟩
  · rw [if_neg drop] at check
    obtain ⟨t,test,_,same⟩ := check
    change ¬shouldRetire (key l s).space (shiftedView (key l s).space (takenWord l s) n (liveByte s c.cpu)) at drop
    rw [if_neg drop,if_neg drop,List.append_nil]
    exact ⟨t,chainAppend head (chainAppend shift test),same.trans done⟩

theorem rewriteBound (b space take : Word) (n : Nat) (m : Bytes) (small : n < 4) :
    (rewriteTrace b space take n m).length ≤ 68 := by
  unfold rewriteTrace
  split <;> simp only [List.length_append,shiftTraceLen,slideTraceLen,shiftHeadTrace,retireCheck,
    retireTrace,List.length_cons,List.length_nil] <;> omega

theorem rewriteSafe (entry : Entered machine l s) (ctx : Changes l s last)
    (size : (countWord l s).toNat = n+1) (m : Bytes) :
    ∀ o ∈ rewriteTrace l.actualEntry (key l s).space (takenWord l s) n m,
      Safe .linuxRV machine.image (machine.byte s) (key l s) o := by
  intro o mem
  simp only [rewriteTrace,List.mem_append] at mem
  rcases mem with head | loop | check | tail
  · exact shiftHeadSafe entry ctx _ head
  · exact shiftSafe entry ctx 0 n (by omega) _ loop
  · simp [retireCheck] at check
    rcases check with rfl | rfl
    · exact slotReadSafe entry ctx.small 0 ctx.pos 8 (by decide) 240 (by decide +kernel)
    · exact idleSafe entry 244 (by decide +kernel)
  · split at tail
    · rcases List.mem_append.mp tail with update | move
      · simp [retireTrace] at update
        rcases update with rfl | rfl | rfl
        · exact idleSafe entry 248 (by decide +kernel)
        · exact headerWriteSafe entry ctx 252 (by decide +kernel) 16 (by decide)
        · exact idleSafe entry 256 (by decide +kernel)
      · exact slideSafe entry ctx 0 n (by omega) _ move
    · contradiction

end Quic.CrxCompact.RISCV64
