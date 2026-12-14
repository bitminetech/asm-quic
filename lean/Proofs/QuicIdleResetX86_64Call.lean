import Expected.QuicIdleResetX86_64Call
import Proofs.QuicIdleResetX86_64Entry
import Proofs.QuicIdleResetX86_64Select

namespace Quic.IdleReset.X86_64

open X86
open Quic.PTOPeriodUncapped (apart connectionSize)
open Quic.PTOPeriodUncapped.X86_64 (address nonvolatile ambient)

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

private theorem leaStep (s : Cpu) (dst : GPR) (disp : Int) (live : s.ms = none) :
    step ⟨.lea .q dst {base := some .rsp, disp}, 5⟩ s =
      (s.setReg .q dst (s.regs.rsp + (↑disp : Word))).setRip (s.rip + 5) := by
  change (if s.stopped then s else _) = _
  simp [Cpu.stopped, live, Ea.offset, Regs.get]

theorem callApart (base : Word) (s : Cpu) (wait : Word) {p : Word} {n : Nat}
    (h : apart p n (frameBase s) 72) :
    ∀ item ∈ callWords base s wait, apart p n item.1 8 := by
  have one (off : Nat) (lt : off+8 ≤ 72) :
      apart p n (frameBase s+BitVec.ofNat 64 off) 8 := by
    simpa only [BitVec.add_zero] using subApart h (i := 0) (j := off) (m := n) (n := 8) (by omega) lt
  intro item hi
  simp only [callWords, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact one 32 (by decide)
  · exact one 40 (by decide)
  · simpa only [BitVec.add_zero] using one 0 (by decide)

theorem call_equal : CallExpected := by
  intro base s t r w x wait e ip live memory sp conn selected
  let f := frameBase s
  let q85 := (tested t .rax).setRip (address base 85)
  have code (n : Nat) :
      memoryImage base (((callWords base s wait).take n).foldl
        (fun m (a,v) => m.writeSize .q a v) (spilled s)) = byteImage :=
    imageStable base (spilled s) ((callWords base s wait).take n)
      (imageStable base s.mem (savedWords s) e.image (savedApart s e.codeStack))
      (fun a ha => callApart base s wait e.codeStack a (List.mem_of_mem_take ha))
  have imageSpill : memoryImage base (spilled s) = byteImage :=
    imageStable base s.mem (savedWords s) e.image (savedApart s e.codeStack)
  have imageT : memoryImage base t.mem = byteImage := (congrArg (memoryImage base) memory).trans imageSpill
  have step82 : Fetched base t [plain base 82] q85 := by
    refine fetched base 82 _ _ ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ _
      imageT live ip rfl (by decide) ?_ ?_
    · change (t.rip, none, none) = _
      rw [ip]
      rfl
    · rw [testReg t .rax live]
      change (tested t .rax).setRip (t.rip+3) = _
      rw [ip, show address base 82 + (3 : Word) = address base 85 from sumAddr base 82 3]
  have flag : Cc.eval .e q85.flags = decide (wait = 0) := by
    change Cc.eval .e (tested t .rax).flags = _
    rw [testZero, show t.regs.get .rax = wait from selected]
  have image85 : memoryImage base q85.mem = byteImage := imageT
  by_cases disabled : wait = 0
  · let u := q85.setRip (address base 176)
    have step85 : Fetched base q85 [plain base 85] u := by
      refine fetched base 85 _ _ ⟨.jcc .e 89, 2⟩ _ image85 live rfl rfl (by decide) rfl ?_
      have target : canonical (q85.rip + 2 + (↑(89 : Int) : Word)) = true := by
        change canonical (address base 85 + 2 + 89) = true
        rw [show address base 85 + 2 + 89 = address base 176 by unfold address; bv_omega]
        exact e.codeCanonical 176 (by decide)
      have yes : Cc.eval .e q85.flags = true := by simp only [flag, disabled, decide_true]
      refine (jumpTake q85 .e 89 live yes target).trans ?_
      change q85.setRip (address base 85 + 2 + 89) = _
      rw [show address base 85 + 2 + 89 = address base 176 by unfold address; bv_omega]
    exact ⟨u, by simpa [callTrace, disabled] using append step82 step85, live, rfl, rfl, conn,
      by simp only [disabled, if_true]; exact ⟨rfl, memory, sp⟩⟩
  · let q87 := q85.setRip (address base 87)
    let q92 := {q87 with mem := (spilled s).writeSize .q (f+32) wait, rip := address base 92}
    let q101 := {q92 with mem := q92.mem.writeSize .q (f+40) 2, rip := address base 101}
    let q106 := move q101 .rsi (f+40) (address base 106)
    let q111 := move q106 .rdx (f+48) (address base 111)
    let u := {(move q111 .rsp f (ptoBase base)) with mem := callMemory base s wait}
    have step85 : Fetched base q85 [plain base 85] q87 := by
      refine fetched base 85 _ _ ⟨.jcc .e 89, 2⟩ _ image85 live rfl rfl (by decide) rfl ?_
      have no : Cc.eval .e q85.flags = false := by simp only [flag, disabled, decide_false]
      exact (jumpSkip q85 .e 89 live no).trans (congrArg q85.setRip (sumAddr base 85 2))
    have p32 : t.regs.rsp+24 = f+32 := by rw [sp, BitVec.add_assoc]; rfl
    have p40 : t.regs.rsp+32 = f+40 := by rw [sp, BitVec.add_assoc]; rfl
    have p48 : t.regs.rsp+40 = f+48 := by rw [sp, BitVec.add_assoc]; rfl
    have p0 : t.regs.rsp-8 = f := by rw [sp]; change frameBase s + 8 - 8 = frameBase s; bv_omega
    have step87 : Fetched base q87 [(address base 87, none, some (f+32,8))] q92 := by
      refine fetched base 87 _ _ ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩ _
        image85 live rfl rfl (by decide) ?_ ?_
      · change (address base 87, none, some (t.regs.rsp+0#64+24,8)) = _
        rw [BitVec.add_zero, p32]
      · refine (storeStep q87 (.reg .rax) wait .rsp 24 5 live (Or.inr ⟨.rax,rfl,selected.symm⟩)).trans ?_
        change {q87 with mem := t.mem.writeSize .q (t.regs.rsp+24) wait, rip := address base 87 + BitVec.ofNat 64 5} = _
        rw [memory, p32, sumAddr]
    have step92 : Fetched base q92 [(address base 92, none, some (f+40,8))] q101 := by
      refine fetched base 92 _ _ ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 2), 9⟩ _
        (code 1) live rfl rfl (by decide) ?_ ?_
      · change (address base 92, none, some (t.regs.rsp + 0#64+32,8)) = _
        rw [BitVec.add_zero, p40]
      · refine (storeStep q92 (.imm 2) 2 .rsp 32 9 live (Or.inl rfl)).trans ?_
        change {q92 with mem := q92.mem.writeSize .q (t.regs.rsp+32) 2, rip := address base 92 + BitVec.ofNat 64 9} = _
        rw [p40, sumAddr]
    have step101 : Fetched base q101 [plain base 101] q106 := by
      refine fetched base 101 _ _ ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ _
        (code 2) live rfl rfl (by decide) rfl ?_
      refine (leaStep q101 .rsi 32 live).trans ?_
      change move q101 .rsi (t.regs.rsp+32) (address base 101+BitVec.ofNat 64 5) = _
      rw [p40, sumAddr]
    have step106 : Fetched base q106 [plain base 106] q111 := by
      refine fetched base 106 _ _ ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩ _
        (code 2) live rfl rfl (by decide) rfl ?_
      refine (leaStep q106 .rdx 40 live).trans ?_
      change move q106 .rdx (t.regs.rsp+40) (address base 106+BitVec.ofNat 64 5) = _
      rw [p48, sumAddr]
    have step111 : Fetched base q111 [(address base 111, none, some (f,8))] u := by
      refine fetched base 111 _ _ ⟨.call (.rel (-932)), 5⟩ _
        (code 2) live rfl rfl (by decide) ?_ ?_
      · change (address base 111, none, some (t.regs.rsp-8,8)) = _
        rw [p0]
      · have target : address base 111 + 5 + (-932 : Word) = ptoBase base := by unfold address ptoBase; bv_omega
        have ok : canonical (q111.rip + 5 + (-932 : Word)) = true := by
          change canonical (address base 111 + 5 + (-932 : Word)) = true
          rw [target]
          simpa only [address, show BitVec.ofNat 64 0 = (0#64) from rfl, BitVec.add_zero] using e.ptoCanonical 0 (by decide)
        refine (call_effect q111 (-932 : Word) live ok).trans ?_
        change {q111 with
          regs := q111.regs.set .rsp (t.regs.rsp-8)
          mem := q111.mem.writeSize .q (t.regs.rsp-8) (address base 111+5)
          rip := address base 111+5+(-932 : Word)} = _
        rw [p0, target, show address base 111+5 = continuation base by unfold address continuation; bv_omega]
        rfl
    exact ⟨u, by
      dsimp only [callTrace]
      rw [if_neg disabled]
      have path := append step82 (append step85 (append step87 (append step92
        (append step101 (append step106 step111)))))
      exact path, live, rfl, rfl, conn,
        by simp only [disabled, if_false]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

end Quic.IdleReset.X86_64
