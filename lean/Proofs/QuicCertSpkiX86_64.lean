import Proofs.QuicCertSpkiX86_64Steps

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

namespace Quic.CertSpki.X86_64
open X86
open Quic.Put24.Contract (Load)
open Quic.Baseline (Address)

local macro "prove_prefix_frame" : tactic =>
  `(tactic| (refine ⟨?_, rfl, rfl, rfl⟩
             intro r e0 e1 e2 e3
             cases r <;> first | rfl | contradiction))

private theorem beginFrame (s : Cpu) (base : Address) (n : Word) :
    Frame s (atPC (zeroed {s with regs := {s.regs with rcx := n}}) base 5) := by
  prove_prefix_frame

private theorem loadFrame (s : Cpu) (base : Address) (i : Nat) (v : Word) :
    Frame s (atPC {s with regs := {s.regs with r8 := v}} base i) := by
  prove_prefix_frame

private theorem compareFrame (s : Cpu) (base : Address) (i : Nat) (sz : Size) (a b : Word) :
    Frame s (atPC (compared s sz a b) base i) := by
  prove_prefix_frame

private theorem kindFrame (s : Cpu) (base : Address) (v : Word) :
    Frame s (atPC {s with regs := {s.regs with rax := v}} base 104) := by
  prove_prefix_frame

set_option maxHeartbeats 1800000 in
private theorem leaves {os : OS} (l : Load os.profile) (s : Cpu) (h : Loaded os l s) :
    ∃ t, Executes l.actualEntry ((trace (key (os := os) l s)).take
      ((trace (key (os := os) l s)).length-3)) s t ∧
      t.rip = address l.actualEntry 104 ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp ∧ Frame s t ∧ t.regs.rax = (reference (key (os := os) l s).bytes).2 := by
  let base := l.actualEntry
  let p := key (os := os) l s
  change ∃ t, Executes base ((trace p).take ((trace p).length - 3)) s t ∧
    t.rip = address base 104 ∧ t.mem = s.mem ∧ t.ms = none ∧
    t.regs.rsp = s.regs.rsp ∧ Frame s t ∧ t.regs.rax = (reference p.bytes).2
  let n := extent s
  let ph := s.mem.readSize .q s.regs.rdi
  let po := s.mem.readSize .q (address s.regs.rdi 8)
  let pcv := s.mem.readSize .q (address s.regs.rdi 16)
  let pt := s.mem.readSize .b (address s.regs.rdi 24)
  let eh := s.mem.readSize .q s.regs.rdi
  let et := s.mem.readSize .w (address s.regs.rdi 8)
  have preview : route p.bytes = wordRoute n.toNat ph po pcv pt eh et := memoryRoute _ _ _
  have canon71 := h.codeCanonical 71 (by decide)
  have canon104 := h.codeCanonical 104 (by decide)
  let a := atPC (zeroed {s with regs := {s.regs with rcx := n}}) base 5
  have framea : Frame s a := beginFrame s base n
  have ranA : Executes base [readAt base 0 s.regs.rsi 8, event base 3] s a :=
    beginCall base s h.pc h.image h.live
  have r2 := test_2 base a rfl h.image h.live canon71
  change Executes base _ a (atPC (compared a .q n 89) base (if n ≠ 89#64 then 71 else 11)) at r2
  by_cases c0 : n = 89#64
  · rw [if_neg (not_not_intro c0)] at r2
    let v0 := atPC (compared a .q n 89) base 11
    have framev0 : Frame s v0 := frameTrans framea (compareFrame a base 11 .q n 89)
    have size0 : n.toNat = 89 := by rw [c0]; decide
    have r4 := load_4 base v0 rfl h.image h.live
    let u5 := atPC {v0 with regs := {v0.regs with r8 := 0xce48862a07061330}} base 21
    have frameu5 : Frame s u5 := frameTrans framev0 (loadFrame v0 base 21 0xce48862a07061330)
    have r5 := test_5 base u5 rfl h.image h.live canon104
    change Executes base _ u5 (atPC (compared u5 .q ph 0xce48862a07061330) base (if ph ≠ 0xce48862a07061330#64 then 104 else 26)) at r5
    by_cases c1 : ph = 0xce48862a07061330#64
    · rw [if_neg (not_not_intro c1)] at r5
      let v1 := atPC (compared u5 .q ph 0xce48862a07061330) base 26
      have framev1 : Frame s v1 := frameTrans frameu5 (compareFrame u5 base 26 .q ph 0xce48862a07061330)
      have r7 := load_7 base v1 rfl h.image h.live
      let u8 := atPC {v1 with regs := {v1.regs with r8 := 0x48862a080601023d}} base 36
      have frameu8 : Frame s u8 := frameTrans framev1 (loadFrame v1 base 36 0x48862a080601023d)
      have r8 := test_8 base u8 rfl h.image h.live canon104
      change Executes base _ u8 (atPC (compared u8 .q po 0x48862a080601023d) base (if po ≠ 0x48862a080601023d#64 then 104 else 42)) at r8
      by_cases c2 : po = 0x48862a080601023d#64
      · rw [if_neg (not_not_intro c2)] at r8
        let v2 := atPC (compared u8 .q po 0x48862a080601023d) base 42
        have framev2 : Frame s v2 := frameTrans frameu8 (compareFrame u8 base 42 .q po 0x48862a080601023d)
        have r10 := load_10 base v2 rfl h.image h.live
        let u11 := atPC {v2 with regs := {v2.regs with r8 := 0x42030701033dce}} base 52
        have frameu11 : Frame s u11 := frameTrans framev2 (loadFrame v2 base 52 0x42030701033dce)
        have r11 := test_11 base u11 rfl h.image h.live canon104
        change Executes base _ u11 (atPC (compared u11 .q pcv 0x42030701033dce) base (if pcv ≠ 0x42030701033dce#64 then 104 else 58)) at r11
        by_cases c3 : pcv = 0x42030701033dce#64
        · rw [if_neg (not_not_intro c3)] at r11
          let v3 := atPC (compared u11 .q pcv 0x42030701033dce) base 58
          have framev3 : Frame s v3 := frameTrans frameu11 (compareFrame u11 base 58 .q pcv 0x42030701033dce)
          have r13 := test_13 base v3 rfl h.image h.live canon104
          change Executes base _ v3 (atPC (compared v3 .b pt 0x4) base (if pt ≠ 0x4#64 then 104 else 64)) at r13
          by_cases c4 : pt = 0x4#64
          · rw [if_neg (not_not_intro c4)] at r13
            let v4 := atPC (compared v3 .b pt 0x4) base 64
            have framev4 : Frame s v4 := frameTrans framev3 (compareFrame v3 base 64 .b pt 0x4)
            have r15 := p256Kind base v4 rfl h.image h.live canon104
            let u16 := atPC {v4 with regs := {v4.regs with rax := 1}} base 104
            have frameu16 : Frame s u16 := frameTrans framev4 (kindFrame v4 base 1)
            have path : route p.bytes = .p256 := by simp [preview, wordRoute, size0, c1, c2, c3, c4]
            refine ⟨u16, ?_, rfl, rfl, h.live, rfl, ?_, ?_⟩
            · rw [trace, path]
              exact join ranA (join r2 (join r4 (join r5 (join r7 (join r8 (join r10 (join r11 (join r13 (r15)))))))))
            · exact frameu16
            · rw [reference_correct, routeValue, path]; rfl
          · rw [if_pos c4] at r13
            let v4 := atPC (compared v3 .b pt 0x4) base 104
            have framev4 : Frame s v4 := frameTrans framev3 (compareFrame v3 base 104 .b pt 0x4)
            have path : route p.bytes = .p256Tail := by simp [preview, wordRoute, size0, c1, c2, c3, c4]
            refine ⟨v4, ?_, rfl, rfl, h.live, rfl, ?_, ?_⟩
            · rw [trace, path]
              exact join ranA (join r2 (join r4 (join r5 (join r7 (join r8 (join r10 (join r11 (r13))))))))
            · exact framev4
            · rw [reference_correct, routeValue, path]; rfl
        · rw [if_pos c3] at r11
          let v3 := atPC (compared u11 .q pcv 0x42030701033dce) base 104
          have framev3 : Frame s v3 := frameTrans frameu11 (compareFrame u11 base 104 .q pcv 0x42030701033dce)
          have path : route p.bytes = .p256Curve := by simp [preview, wordRoute, size0, c1, c2, c3]
          refine ⟨v3, ?_, rfl, rfl, h.live, rfl, ?_, ?_⟩
          · rw [trace, path]
            exact join ranA (join r2 (join r4 (join r5 (join r7 (join r8 (join r10 (r11)))))))
          · exact framev3
          · rw [reference_correct, routeValue, path]; rfl
      · rw [if_pos c2] at r8
        let v2 := atPC (compared u8 .q po 0x48862a080601023d) base 104
        have framev2 : Frame s v2 := frameTrans frameu8 (compareFrame u8 base 104 .q po 0x48862a080601023d)
        have path : route p.bytes = .p256Oid := by simp [preview, wordRoute, size0, c1, c2]
        refine ⟨v2, ?_, rfl, rfl, h.live, rfl, ?_, ?_⟩
        · rw [trace, path]
          exact join ranA (join r2 (join r4 (join r5 (join r7 (r8)))))
        · exact framev2
        · rw [reference_correct, routeValue, path]; rfl
    · rw [if_pos c1] at r5
      let v1 := atPC (compared u5 .q ph 0xce48862a07061330) base 104
      have framev1 : Frame s v1 := frameTrans frameu5 (compareFrame u5 base 104 .q ph 0xce48862a07061330)
      have path : route p.bytes = .p256Head := by simp [preview, wordRoute, size0, c1]
      refine ⟨v1, ?_, rfl, rfl, h.live, rfl, ?_, ?_⟩
      · rw [trace, path]
        exact join ranA (join r2 (join r4 (r5)))
      · exact framev1
      · rw [reference_correct, routeValue, path]; rfl
  · rw [if_pos c0] at r2
    let v0 := atPC (compared a .q n 89) base 71
    have framev0 : Frame s v0 := frameTrans framea (compareFrame a base 71 .q n 89)
    have size0 : n.toNat ≠ 89 := fun e => c0 (BitVec.eq_of_toNat_eq e)
    have r17 := test_17 base v0 rfl h.image h.live canon104
    change Executes base _ v0 (atPC (compared v0 .q n 42) base (if n ≠ 42#64 then 104 else 77)) at r17
    by_cases c5 : n = 42#64
    · rw [if_neg (not_not_intro c5)] at r17
      let v5 := atPC (compared v0 .q n 42) base 77
      have framev5 : Frame s v5 := frameTrans framev0 (compareFrame v0 base 77 .q n 42)
      have size5 : n.toNat = 42 := by rw [c5]; decide
      have r19 := load_19 base v5 rfl h.image h.live
      let u20 := atPC {v5 with regs := {v5.regs with r8 := 0x370652b03060530}} base 87
      have frameu20 : Frame s u20 := frameTrans framev5 (loadFrame v5 base 87 0x370652b03060530)
      have r20 := test_20 base u20 rfl h.image h.live canon104
      change Executes base _ u20 (atPC (compared u20 .q eh 0x370652b03060530) base (if eh ≠ 0x370652b03060530#64 then 104 else 92)) at r20
      by_cases c6 : eh = 0x370652b03060530#64
      · rw [if_neg (not_not_intro c6)] at r20
        let v6 := atPC (compared u20 .q eh 0x370652b03060530) base 92
        have framev6 : Frame s v6 := frameTrans frameu20 (compareFrame u20 base 92 .q eh 0x370652b03060530)
        have r22 := test_22 base v6 rfl h.image h.live canon104
        change Executes base _ v6 (atPC (compared v6 .w et 0x21) base (if et ≠ 0x21#64 then 104 else 99)) at r22
        by_cases c7 : et = 0x21#64
        · rw [if_neg (not_not_intro c7)] at r22
          let v7 := atPC (compared v6 .w et 0x21) base 99
          have framev7 : Frame s v7 := frameTrans framev6 (compareFrame v6 base 99 .w et 0x21)
          have r24 := edKind base v7 rfl h.image h.live
          let u25 := atPC {v7 with regs := {v7.regs with rax := 2}} base 104
          have frameu25 : Frame s u25 := frameTrans framev7 (kindFrame v7 base 2)
          have path : route p.bytes = .ed := by simp [preview, wordRoute, size0, size5, c6, c7]
          refine ⟨u25, ?_, rfl, rfl, h.live, rfl, ?_, ?_⟩
          · rw [trace, path]
            exact join ranA (join r2 (join r17 (join r19 (join r20 (join r22 (r24))))))
          · exact frameu25
          · rw [reference_correct, routeValue, path]; rfl
        · rw [if_pos c7] at r22
          let v7 := atPC (compared v6 .w et 0x21) base 104
          have framev7 : Frame s v7 := frameTrans framev6 (compareFrame v6 base 104 .w et 0x21)
          have path : route p.bytes = .edTail := by simp [preview, wordRoute, size0, size5, c6, c7]
          refine ⟨v7, ?_, rfl, rfl, h.live, rfl, ?_, ?_⟩
          · rw [trace, path]
            exact join ranA (join r2 (join r17 (join r19 (join r20 (r22)))))
          · exact framev7
          · rw [reference_correct, routeValue, path]; rfl
      · rw [if_pos c6] at r20
        let v6 := atPC (compared u20 .q eh 0x370652b03060530) base 104
        have framev6 : Frame s v6 := frameTrans frameu20 (compareFrame u20 base 104 .q eh 0x370652b03060530)
        have path : route p.bytes = .edHead := by simp [preview, wordRoute, size0, size5, c6]
        refine ⟨v6, ?_, rfl, rfl, h.live, rfl, ?_, ?_⟩
        · rw [trace, path]
          exact join ranA (join r2 (join r17 (join r19 (r20))))
        · exact framev6
        · rw [reference_correct, routeValue, path]; rfl
    · rw [if_pos c5] at r17
      let v5 := atPC (compared v0 .q n 42) base 104
      have framev5 : Frame s v5 := frameTrans framev0 (compareFrame v0 base 104 .q n 42)
      have size5 : n.toNat ≠ 42 := fun e => c5 (BitVec.eq_of_toNat_eq e)
      have path : route p.bytes = .wrongLength := by simp [preview, wordRoute, size0, size5]
      refine ⟨v5, ?_, rfl, rfl, h.live, rfl, ?_, ?_⟩
      · rw [trace, path]
        exact join ranA (join r2 (r17))
      · exact framev5
      · rw [reference_correct, routeValue, path]; rfl

private theorem traceSafe (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (e : Access) (he : e ∈ trace p) :
    (region p.entry (imageExtent os.profile)).Contains e.pc ∧
      AllowsRead os.profile p e.read ∧ AllowsWrite p e.write ∧
      e.pc ∈ ordinary p.entry := by
  obtain ⟨loc, hloc, rfl⟩ := List.mem_map.mp he
  have approved (r : Route) : ∀ loc ∈ traceSites r, ApprovedSite os.profile offsets r loc := by
    have check : (traceSites r).all (fun i => decide (ApprovedSite os.profile offsets r i)) = true := by
      cases os <;> cases r <;> decide +kernel
    intro i hi
    exact of_decide_eq_true (List.all_eq_true.mp check i hi)
  exact approved_observation p g loc (approved _ loc hloc)

private theorem suffixTrace (p : Public) :
    (trace p).drop ((trace p).length - 3) =
      [writeAt p.entry 104 p.output 8, event p.entry 107, readAt p.entry 109 p.stack 8] := by
  unfold trace
  cases route p.bytes <;> rfl

private theorem modelExec (os : OS) (l : Load os.profile) (s : Cpu) (h : Loaded os l s) :
    ∃ t, (registered os).run l s (trace (key (os := os) l s)) t ∧
      t.regs.rax = 0 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ Frame s t ∧
      t.mem = s.mem.writeSize .q s.regs.rdx (reference (key (os := os) l s).bytes).2 := by
  let base := l.actualEntry
  let p := key (os := os) l s
  obtain ⟨u, ran, pc, mem, live, spEq, frame, value⟩ := leaves l s h
  have outEq : u.regs.rdx = s.regs.rdx :=
    frame.1 .rdx (by decide) (by decide) (by decide) (by decide)
  have apart (i : Nat) (hi : i < 8) (j : Nat) (hj : j < 110) :
      address base j ≠ address u.regs.rdx i := by
    rw [outEq]
    intro same
    have outIn := address_inside p.output 8 i h.geometry.outputValid hi
    have codeIn := address_inside p.entry 110 j (by cases os <;> exact h.geometry.codeValid) hj
    change address p.entry j = address p.output i at same
    exact h.geometry.separatedImage _ outIn (by rw [← same]; cases os <;> exact codeIn)
  have stackApart (i : Nat) (hi : i < 8) (j : Nat) (hj : j < 8) :
      address u.regs.rsp j ≠ address u.regs.rdx i := by
    rw [outEq, spEq]
    intro same
    have outIn := address_inside p.output 8 i h.geometry.outputValid hi
    have inStack := address_inside p.stack 8 j (by cases os <;> exact h.geometry.stackValid) hj
    change address p.stack j = address p.output i at same
    exact h.geometry.separatedStack _ outIn (by rw [← same]; cases os <;> exact inStack)
  have im : HasImage base u.mem := mem ▸ h.image
  have word : u.mem.readSize .q u.regs.rsp = callReturn l := by rw [mem, spEq]; exact h.returnWord
  obtain ⟨ending, finalFrame⟩ := finish base u (callReturn l) pc im live h.canonical word apart stackApart
  rw [outEq, spEq] at ending
  let t := finished u (callReturn l)
  have combined := join ran ending
  have actual : Executes base (trace p) s t := by
    change Executes base ((trace p).take ((trace p).length - 3) ++
      [writeAt p.entry 104 p.output 8, event p.entry 107, readAt p.entry 109 p.stack 8]) s t at combined
    rw [← suffixTrace p, List.take_append_drop] at combined
    exact combined
  refine ⟨t, ⟨actual, rfl, ?_⟩, rfl, live, ?_, frameTrans frame finalFrame, ?_⟩
  · intro e member eq
    apply h.returnOutside
    rw [← eq]
    cases os <;> exact (traceSafe _ p h.geometry e member).1
  · change u.regs.rsp + 8 = _
    rw [spEq]
  · change u.mem.writeSize .q u.regs.rdx u.regs.rax = _
    rw [mem, outEq, value]

private theorem baseline (os : OS) : Quic.Baseline.Equal (requirements (registered os)) := by
  let m := registered os
  have result (l : Load os.profile) (s t : Cpu) (events : List Access)
      (h : Loaded os l s) (run : m.run l s events t) :
      t.regs.rax = 0 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ Frame s t ∧
      t.mem = s.mem.writeSize .q s.regs.rdx (reference (key (os := os) l s).bytes).2 ∧
      events = trace (key (os := os) l s) := by
    obtain ⟨u, eval, status, live, sp, frame, mem⟩ := modelExec os l s h
    obtain ⟨eq, eqTrace⟩ := uniqueReturn run.1 eval.1 run.2.1 eval.2.1 run.2.2 eval.2.2
    subst t
    exact ⟨status, live, sp, frame, mem, eqTrace⟩
  apply completed m
  · intro l s t h run
    exact (result l s t _ h run).1
  · intro l s t h run
    let p := key (os := os) l s
    have mem := (result l s t _ h run).2.2.2.2.1
    change t.mem.readSize .q p.output = (reference p.bytes).2 ∧
      (∀ a, ¬ (region p.output 8).Contains a → t.mem.read a = s.mem.read a) ∧ True
    rw [mem]
    refine ⟨roundtrip_readSize_writeSize_q _ _ _, ?_, trivial⟩
    intro a outside
    apply memoryOther
    intro i hi eq
    exact outside (eq ▸ address_inside p.output 8 i h.geometry.outputValid hi)
  · intro l s h e member
    obtain ⟨code, read, write, _⟩ := traceSafe os (key (os := os) l s) h.geometry e member
    exact ⟨by cases os <;> exact code, read, write⟩
  · intro l s t h run
    have r := result l s t _ h run
    exact ⟨run.2.1, r.2.1, r.2.2.1, r.2.2.2.1⟩
  · constructor
    · intro l s h
      obtain ⟨t, run, _⟩ := modelExec os l s h
      exact ⟨t, run⟩
    · intro l s h
      let p := key (os := os) l s
      change (trace p).length ≤ 20
      unfold trace
      rw [List.length_map]
      cases route p.bytes <;> decide +kernel
  · intro l s t events h run
    exact (result l s t events h run).2.2.2.2.2
  · intro l s h
    apply List.filterMap_eq_nil_iff.mpr
    intro e member
    have pc := (traceSafe os (key (os := os) l s) h.geometry e member).2.2.2
    change (if e.pc ∈ ordinary l.actualEntry then none else some _) = none
    exact if_pos (show e.pc ∈ ordinary l.actualEntry from pc)

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.CertSpki.X86_64
