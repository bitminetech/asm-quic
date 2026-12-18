import Proofs.QuicCertSpkiARM64Steps

set_option maxHeartbeats 12000000
set_option maxRecDepth 50000

namespace Quic.CertSpki.ARM64
open Arm64
open Quic.Baseline (Address)

open Quic.Put24.Contract (Load)
set_option maxHeartbeats 14000000 in
private theorem leaves {os : OS} (l : Load os.profile) (s : State) (h : Loaded os l s) :
    ∃ t, Executes l.actualEntry ((trace (key (os := os) l s)).take
      ((trace (key (os := os) l s)).length-3)) s t ∧
      t.pc = site l.actualEntry 43 ∧ t.mem = s.mem ∧ t.status = .Running ∧
      Frame s t ∧ t.readReg64 .x4 = (reference (key (os := os) l s).bytes).2 := by
  let base := l.actualEntry
  let p := key (os := os) l s
  change ∃ t, Executes base ((trace p).take ((trace p).length-3)) s t ∧
    t.pc = site base 43 ∧ t.mem = s.mem ∧ t.status = .Running ∧
    Frame s t ∧ t.readReg64 .x4 = (reference p.bytes).2
  let n := s.mem.read64 (count s)
  let ph := s.mem.read64 (address (input s) 0)
  let po := s.mem.read64 (address (input s) 8)
  let pcv := s.mem.read64 (address (input s) 16)
  let pt := (s.mem.read8 (address (input s) 24)).zeroExtend 64
  let eh := s.mem.read64 (address (input s) 0)
  let et := (s.mem.read16 (address (input s) 8)).zeroExtend 64
  have preview : route p.bytes = wordRoute n.toNat ph po pcv pt eh et := by
    change route (slice s.mem.read8 (input s) n.toNat) = _
    simpa [ph, po, pcv, pt, eh, et, packRead64, packRead16, packRead32, packRead8, address] using
      slice_route s.mem.read8 (input s) n.toNat
  let a := writeAtSite base 1 s .x3 n
  have firstPC : s.pc = site base 0 := by simpa [site, address, base] using h.pc
  have countRead : s.mem.canRead (address (s.readReg64 .x1) 0) 8 = true :=
    by simpa [address, count] using h.countReadable
  have ra : Executes base [readAt base 0 (count s) 8] s a := by
    simpa [a, count, n, address] using load_0 base s firstPC h.image h.live countRead
  have fa : Frame s a := storeFrame base 1 s .x3 n (by simp)
  let b := writeAtSite base 2 a .x4 0
  have rb := move_1 base a rfl h.image h.live
  have fb : Frame s b := frameTrans fa (storeFrame base 2 a .x4 0 (by simp))
  have r2 := test_2 base b rfl h.image h.live
  change Executes base _ b (comparedAt base (if n ≠ 89#64 then 30 else 4) b n 89) at r2
  by_cases c0 : n = 89#64
  · rw [if_neg (not_not_intro c0)] at r2
    let v0 := comparedAt base 4 b n 89
    have fv0 : Frame s v0 := frameTrans fb (compareFrame base 4 b n 89)
    have size0 : n.toNat = 89 := by rw [c0]; decide
    have r4 := load_4 base v0 rfl h.image h.live (h.spanReadable 0 8 (by change 8 ≤ n.toNat; omega))
    let u5 := writeAtSite base 5 v0 .x5 ph
    have fu5 : Frame s u5 := frameTrans fv0 (storeFrame base 5 v0 .x5 ph (by simp))
    have r5 := move_5 base u5 rfl h.image h.live
    let u6 := writeAtSite base 6 u5 .x6 0x1330
    have fu6 : Frame s u6 := frameTrans fu5 (storeFrame base 6 u5 .x6 0x1330 (by simp))
    have r6 := move_6 base u6 rfl h.image h.live rfl
    let u7 := writeAtSite base 7 u6 .x6 0x7061330
    have fu7 : Frame s u7 := frameTrans fu6 (storeFrame base 7 u6 .x6 0x7061330 (by simp))
    have r7 := move_7 base u7 rfl h.image h.live rfl
    let u8 := writeAtSite base 8 u7 .x6 0x862a07061330
    have fu8 : Frame s u8 := frameTrans fu7 (storeFrame base 8 u7 .x6 0x862a07061330 (by simp))
    have r8 := move_8 base u8 rfl h.image h.live rfl
    let u9 := writeAtSite base 9 u8 .x6 0xce48862a07061330
    have fu9 : Frame s u9 := frameTrans fu8 (storeFrame base 9 u8 .x6 0xce48862a07061330 (by simp))
    have r9 := test_9 base u9 rfl h.image h.live
    change Executes base _ u9 (comparedAt base (if ph ≠ 0xce48862a07061330#64 then 43 else 11) u9 ph 0xce48862a07061330) at r9
    by_cases c1 : ph = 0xce48862a07061330#64
    · rw [if_neg (not_not_intro c1)] at r9
      let v1 := comparedAt base 11 u9 ph 0xce48862a07061330
      have fv1 : Frame s v1 := frameTrans fu9 (compareFrame base 11 u9 ph 0xce48862a07061330)
      have r11 := load_11 base v1 rfl h.image h.live (h.spanReadable 8 8 (by change 16 ≤ n.toNat; omega))
      let u12 := writeAtSite base 12 v1 .x5 po
      have fu12 : Frame s u12 := frameTrans fv1 (storeFrame base 12 v1 .x5 po (by simp))
      have r12 := move_12 base u12 rfl h.image h.live
      let u13 := writeAtSite base 13 u12 .x6 0x23d
      have fu13 : Frame s u13 := frameTrans fu12 (storeFrame base 13 u12 .x6 0x23d (by simp))
      have r13 := move_13 base u13 rfl h.image h.live rfl
      let u14 := writeAtSite base 14 u13 .x6 0x601023d
      have fu14 : Frame s u14 := frameTrans fu13 (storeFrame base 14 u13 .x6 0x601023d (by simp))
      have r14 := move_14 base u14 rfl h.image h.live rfl
      let u15 := writeAtSite base 15 u14 .x6 0x2a080601023d
      have fu15 : Frame s u15 := frameTrans fu14 (storeFrame base 15 u14 .x6 0x2a080601023d (by simp))
      have r15 := move_15 base u15 rfl h.image h.live rfl
      let u16 := writeAtSite base 16 u15 .x6 0x48862a080601023d
      have fu16 : Frame s u16 := frameTrans fu15 (storeFrame base 16 u15 .x6 0x48862a080601023d (by simp))
      have r16 := test_16 base u16 rfl h.image h.live
      change Executes base _ u16 (comparedAt base (if po ≠ 0x48862a080601023d#64 then 43 else 18) u16 po 0x48862a080601023d) at r16
      by_cases c2 : po = 0x48862a080601023d#64
      · rw [if_neg (not_not_intro c2)] at r16
        let v2 := comparedAt base 18 u16 po 0x48862a080601023d
        have fv2 : Frame s v2 := frameTrans fu16 (compareFrame base 18 u16 po 0x48862a080601023d)
        have r18 := load_18 base v2 rfl h.image h.live (h.spanReadable 16 8 (by change 24 ≤ n.toNat; omega))
        let u19 := writeAtSite base 19 v2 .x5 pcv
        have fu19 : Frame s u19 := frameTrans fv2 (storeFrame base 19 v2 .x5 pcv (by simp))
        have r19 := move_19 base u19 rfl h.image h.live
        let u20 := writeAtSite base 20 u19 .x6 0x3dce
        have fu20 : Frame s u20 := frameTrans fu19 (storeFrame base 20 u19 .x6 0x3dce (by simp))
        have r20 := move_20 base u20 rfl h.image h.live rfl
        let u21 := writeAtSite base 21 u20 .x6 0x1033dce
        have fu21 : Frame s u21 := frameTrans fu20 (storeFrame base 21 u20 .x6 0x1033dce (by simp))
        have r21 := move_21 base u21 rfl h.image h.live rfl
        let u22 := writeAtSite base 22 u21 .x6 0x30701033dce
        have fu22 : Frame s u22 := frameTrans fu21 (storeFrame base 22 u21 .x6 0x30701033dce (by simp))
        have r22 := move_22 base u22 rfl h.image h.live rfl
        let u23 := writeAtSite base 23 u22 .x6 0x42030701033dce
        have fu23 : Frame s u23 := frameTrans fu22 (storeFrame base 23 u22 .x6 0x42030701033dce (by simp))
        have r23 := test_23 base u23 rfl h.image h.live
        change Executes base _ u23 (comparedAt base (if pcv ≠ 0x42030701033dce#64 then 43 else 25) u23 pcv 0x42030701033dce) at r23
        by_cases c3 : pcv = 0x42030701033dce#64
        · rw [if_neg (not_not_intro c3)] at r23
          let v3 := comparedAt base 25 u23 pcv 0x42030701033dce
          have fv3 : Frame s v3 := frameTrans fu23 (compareFrame base 25 u23 pcv 0x42030701033dce)
          have r25 := load_25 base v3 rfl h.image h.live (h.spanReadable 24 1 (by change 25 ≤ n.toNat; omega))
          let u26 := writeAtSite base 26 v3 .x5 pt
          have fu26 : Frame s u26 := frameTrans fv3 (storeFrame base 26 v3 .x5 pt (by simp))
          have r26 := test_26 base u26 rfl h.image h.live
          change Executes base _ u26 (comparedAt base (if pt ≠ 0x4#64 then 43 else 28) u26 pt 0x4) at r26
          by_cases c4 : pt = 0x4#64
          · rw [if_neg (not_not_intro c4)] at r26
            let v4 := comparedAt base 28 u26 pt 0x4
            have fv4 : Frame s v4 := frameTrans fu26 (compareFrame base 28 u26 pt 0x4)
            have r28 := move_28 base v4 rfl h.image h.live
            let u29 := writeAtSite base 29 v4 .x4 1
            have fu29 : Frame s u29 := frameTrans fv4 (storeFrame base 29 v4 .x4 1 (by simp))
            have r29 := pJump base u29 rfl h.image h.live
            let u30 := u29.setPC (site base 43)
            have fu30 : Frame s u30 := frameTrans fu29 (jumpFrame base 43 u29)
            have path : route p.bytes = .p256 := by simp [preview, wordRoute, size0, c1, c2, c3, c4]
            refine ⟨u30, ?_, rfl, rfl, h.live, fu30, ?_⟩
            · rw [trace, path]
              exact join ra (join rb (join r2 (join r4 (join r5 (join r6 (join r7 (join r8 (join r9 (join r11 (join r12 (join r13 (join r14 (join r15 (join r16 (join r18 (join r19 (join r20 (join r21 (join r22 (join r23 (join r25 (join r26 (join r28 (r29))))))))))))))))))))))))
            · rw [reference_correct, routeValue, path]; rfl
          · rw [if_pos c4] at r26
            let v4 := comparedAt base 43 u26 pt 0x4
            have fv4 : Frame s v4 := frameTrans fu26 (compareFrame base 43 u26 pt 0x4)
            have path : route p.bytes = .p256Tail := by simp [preview, wordRoute, size0, c1, c2, c3, c4]
            refine ⟨v4, ?_, rfl, rfl, h.live, fv4, ?_⟩
            · rw [trace, path]
              exact join ra (join rb (join r2 (join r4 (join r5 (join r6 (join r7 (join r8 (join r9 (join r11 (join r12 (join r13 (join r14 (join r15 (join r16 (join r18 (join r19 (join r20 (join r21 (join r22 (join r23 (join r25 (r26))))))))))))))))))))))
            · rw [reference_correct, routeValue, path]; rfl
        · rw [if_pos c3] at r23
          let v3 := comparedAt base 43 u23 pcv 0x42030701033dce
          have fv3 : Frame s v3 := frameTrans fu23 (compareFrame base 43 u23 pcv 0x42030701033dce)
          have path : route p.bytes = .p256Curve := by simp [preview, wordRoute, size0, c1, c2, c3]
          refine ⟨v3, ?_, rfl, rfl, h.live, fv3, ?_⟩
          · rw [trace, path]
            exact join ra (join rb (join r2 (join r4 (join r5 (join r6 (join r7 (join r8 (join r9 (join r11 (join r12 (join r13 (join r14 (join r15 (join r16 (join r18 (join r19 (join r20 (join r21 (join r22 (r23))))))))))))))))))))
          · rw [reference_correct, routeValue, path]; rfl
      · rw [if_pos c2] at r16
        let v2 := comparedAt base 43 u16 po 0x48862a080601023d
        have fv2 : Frame s v2 := frameTrans fu16 (compareFrame base 43 u16 po 0x48862a080601023d)
        have path : route p.bytes = .p256Oid := by simp [preview, wordRoute, size0, c1, c2]
        refine ⟨v2, ?_, rfl, rfl, h.live, fv2, ?_⟩
        · rw [trace, path]
          exact join ra (join rb (join r2 (join r4 (join r5 (join r6 (join r7 (join r8 (join r9 (join r11 (join r12 (join r13 (join r14 (join r15 (r16))))))))))))))
        · rw [reference_correct, routeValue, path]; rfl
    · rw [if_pos c1] at r9
      let v1 := comparedAt base 43 u9 ph 0xce48862a07061330
      have fv1 : Frame s v1 := frameTrans fu9 (compareFrame base 43 u9 ph 0xce48862a07061330)
      have path : route p.bytes = .p256Head := by simp [preview, wordRoute, size0, c1]
      refine ⟨v1, ?_, rfl, rfl, h.live, fv1, ?_⟩
      · rw [trace, path]
        exact join ra (join rb (join r2 (join r4 (join r5 (join r6 (join r7 (join r8 (r9))))))))
      · rw [reference_correct, routeValue, path]; rfl
  · rw [if_pos c0] at r2
    let v0 := comparedAt base 30 b n 89
    have fv0 : Frame s v0 := frameTrans fb (compareFrame base 30 b n 89)
    have size0 : n.toNat ≠ 89 := fun e => c0 (BitVec.eq_of_toNat_eq e)
    have r30 := test_30 base v0 rfl h.image h.live
    change Executes base _ v0 (comparedAt base (if n ≠ 42#64 then 43 else 32) v0 n 42) at r30
    by_cases c5 : n = 42#64
    · rw [if_neg (not_not_intro c5)] at r30
      let v5 := comparedAt base 32 v0 n 42
      have fv5 : Frame s v5 := frameTrans fv0 (compareFrame base 32 v0 n 42)
      have size5 : n.toNat = 42 := by rw [c5]; decide
      have r32 := load_32 base v5 rfl h.image h.live (h.spanReadable 0 8 (by change 8 ≤ n.toNat; omega))
      let u33 := writeAtSite base 33 v5 .x5 eh
      have fu33 : Frame s u33 := frameTrans fv5 (storeFrame base 33 v5 .x5 eh (by simp))
      have r33 := move_33 base u33 rfl h.image h.live
      let u34 := writeAtSite base 34 u33 .x6 0x530
      have fu34 : Frame s u34 := frameTrans fu33 (storeFrame base 34 u33 .x6 0x530 (by simp))
      have r34 := move_34 base u34 rfl h.image h.live rfl
      let u35 := writeAtSite base 35 u34 .x6 0x3060530
      have fu35 : Frame s u35 := frameTrans fu34 (storeFrame base 35 u34 .x6 0x3060530 (by simp))
      have r35 := move_35 base u35 rfl h.image h.live rfl
      let u36 := writeAtSite base 36 u35 .x6 0x652b03060530
      have fu36 : Frame s u36 := frameTrans fu35 (storeFrame base 36 u35 .x6 0x652b03060530 (by simp))
      have r36 := move_36 base u36 rfl h.image h.live rfl
      let u37 := writeAtSite base 37 u36 .x6 0x370652b03060530
      have fu37 : Frame s u37 := frameTrans fu36 (storeFrame base 37 u36 .x6 0x370652b03060530 (by simp))
      have r37 := test_37 base u37 rfl h.image h.live
      change Executes base _ u37 (comparedAt base (if eh ≠ 0x370652b03060530#64 then 43 else 39) u37 eh 0x370652b03060530) at r37
      by_cases c6 : eh = 0x370652b03060530#64
      · rw [if_neg (not_not_intro c6)] at r37
        let v6 := comparedAt base 39 u37 eh 0x370652b03060530
        have fv6 : Frame s v6 := frameTrans fu37 (compareFrame base 39 u37 eh 0x370652b03060530)
        have r39 := load_39 base v6 rfl h.image h.live (h.spanReadable 8 2 (by change 10 ≤ n.toNat; omega))
        let u40 := writeAtSite base 40 v6 .x5 et
        have fu40 : Frame s u40 := frameTrans fv6 (storeFrame base 40 v6 .x5 et (by simp))
        have r40 := test_40 base u40 rfl h.image h.live
        change Executes base _ u40 (comparedAt base (if et ≠ 0x21#64 then 43 else 42) u40 et 0x21) at r40
        by_cases c7 : et = 0x21#64
        · rw [if_neg (not_not_intro c7)] at r40
          let v7 := comparedAt base 42 u40 et 0x21
          have fv7 : Frame s v7 := frameTrans fu40 (compareFrame base 42 u40 et 0x21)
          have r42 := move_42 base v7 rfl h.image h.live
          let u43 := writeAtSite base 43 v7 .x4 2
          have fu43 : Frame s u43 := frameTrans fv7 (storeFrame base 43 v7 .x4 2 (by simp))
          have path : route p.bytes = .ed := by simp [preview, wordRoute, size0, size5, c6, c7]
          refine ⟨u43, ?_, rfl, rfl, h.live, fu43, ?_⟩
          · rw [trace, path]
            exact join ra (join rb (join r2 (join r30 (join r32 (join r33 (join r34 (join r35 (join r36 (join r37 (join r39 (join r40 (r42))))))))))))
          · rw [reference_correct, routeValue, path]; rfl
        · rw [if_pos c7] at r40
          let v7 := comparedAt base 43 u40 et 0x21
          have fv7 : Frame s v7 := frameTrans fu40 (compareFrame base 43 u40 et 0x21)
          have path : route p.bytes = .edTail := by simp [preview, wordRoute, size0, size5, c6, c7]
          refine ⟨v7, ?_, rfl, rfl, h.live, fv7, ?_⟩
          · rw [trace, path]
            exact join ra (join rb (join r2 (join r30 (join r32 (join r33 (join r34 (join r35 (join r36 (join r37 (join r39 (r40)))))))))))
          · rw [reference_correct, routeValue, path]; rfl
      · rw [if_pos c6] at r37
        let v6 := comparedAt base 43 u37 eh 0x370652b03060530
        have fv6 : Frame s v6 := frameTrans fu37 (compareFrame base 43 u37 eh 0x370652b03060530)
        have path : route p.bytes = .edHead := by simp [preview, wordRoute, size0, size5, c6]
        refine ⟨v6, ?_, rfl, rfl, h.live, fv6, ?_⟩
        · rw [trace, path]
          exact join ra (join rb (join r2 (join r30 (join r32 (join r33 (join r34 (join r35 (join r36 (r37)))))))))
        · rw [reference_correct, routeValue, path]; rfl
    · rw [if_pos c5] at r30
      let v5 := comparedAt base 43 v0 n 42
      have fv5 : Frame s v5 := frameTrans fv0 (compareFrame base 43 v0 n 42)
      have size5 : n.toNat ≠ 42 := fun e => c5 (BitVec.eq_of_toNat_eq e)
      have path : route p.bytes = .wrongLength := by simp [preview, wordRoute, size0, size5]
      refine ⟨v5, ?_, rfl, rfl, h.live, fv5, ?_⟩
      · rw [trace, path]
        exact join ra (join rb (join r2 (r30)))
      · rw [reference_correct, routeValue, path]; rfl

private def offsets : List Nat := (List.range 46).map (Nat.mul 4)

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
  simpa [ordinary, offsets, List.map_map, Function.comp_def, site] using
    approved_observation p g loc (approved _ loc hloc)

private theorem suffixTrace (p : Public) :
    (trace p).drop ((trace p).length - 3) =
      [writeAt p.entry 172 p.output 8, event p.entry 176, event p.entry 180] := by
  unfold trace
  cases route p.bytes <;> rfl

private theorem modelExec (os : OS) (l : Load os.profile) (s : State) (h : Loaded os l s) :
    ∃ t, (registered os).run l s (trace (key (os := os) l s)) t ∧
      input t = 0 ∧ t.status = .Running ∧ Frame s t ∧
      t.mem = s.mem.write64 (output s) (reference (key (os := os) l s).bytes).2 := by
  let base := l.actualEntry
  let p := key (os := os) l s
  obtain ⟨u, ran, pc, mem, live, frame, value⟩ := leaves l s h
  have outEq : output u = output s := keep_reg frame 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have lrEq : u.readReg64 .lr = s.readReg64 .lr :=
    keep_reg frame 30 (by decide) (by decide) (by decide) (by decide) (by decide)
  have apart (i : Nat) (hi : i < 8) (j : Nat) (hj : j < 184) :
      address base j ≠ address (output u) i := by
    rw [outEq]
    intro same
    have outIn := address_inside p.output 8 i h.geometry.outputValid hi
    have codeIn := address_inside p.entry 184 j (by cases os <;> exact h.geometry.codeValid) hj
    change address p.entry j = address p.output i at same
    exact h.geometry.separatedImage _ outIn (by rw [← same]; cases os <;> exact codeIn)
  have wr : u.mem.canWrite (output u) 8 = true := by rw [outEq, mem]; exact h.outputWritable
  have im : HasImage base u.mem := mem ▸ h.image
  obtain ⟨ending, finalFrame⟩ := finish base u pc im live wr apart
  rw [outEq] at ending
  let t := finished u
  have ret : t.pc = callReturn l := by change u.readReg64 .lr = _; rw [lrEq]; exact h.link
  have combined := join ran ending
  have actual : Executes base (trace p) s t := by
    change Executes base ((trace p).take ((trace p).length - 3) ++
      [writeAt p.entry 172 p.output 8, event p.entry 176, event p.entry 180]) s t at combined
    rw [← suffixTrace p, List.take_append_drop] at combined
    exact combined
  refine ⟨t, ⟨actual, ret, ?_⟩, rfl, live, frameTrans frame finalFrame, ?_⟩
  · intro e member eq
    apply h.returnOutside
    rw [← eq]
    cases os <;> exact (traceSafe _ p h.geometry e member).1
  · change u.mem.write64 (output u) (u.readReg64 .x4) = _
    rw [mem, outEq, value]

private theorem baseline (os : OS) : Quic.Baseline.Equal (requirements (registered os)) := by
  let m := registered os
  have result (l : Load os.profile) (s t : State) (events : List Access)
      (h : Loaded os l s) (run : m.run l s events t) :
      input t = 0 ∧ t.status = .Running ∧ Frame s t ∧
      t.mem = s.mem.write64 (output s) (reference (key (os := os) l s).bytes).2 ∧
      events = trace (key (os := os) l s) := by
    obtain ⟨u, eval, status, live, frame, mem⟩ := modelExec os l s h
    obtain ⟨eq, eqTrace⟩ := uniqueReturn run.1 eval.1 run.2.1 eval.2.1 run.2.2 eval.2.2
    subst t
    exact ⟨status, live, frame, mem, eqTrace⟩
  apply completed m
  · intro l s t h run
    exact (result l s t _ h run).1
  · intro l s t h run
    let p := key (os := os) l s
    have mem := (result l s t _ h run).2.2.2.1
    change t.mem.read64 p.output = (reference p.bytes).2 ∧
      (∀ a, ¬ (region p.output 8).Contains a → t.mem.read8 a = s.mem.read8 a) ∧
      (∀ a, t.mem.perm a = s.mem.perm a)
    rw [mem]
    refine ⟨storeRead _ _ _ (resultKind p.bytes), ?_, fun a => permWrite _ _ a _⟩
    intro a outside
    unfold Memory.read8
    rw [storeOther]
    intro i hi eq
    exact outside (eq ▸ address_inside p.output 8 i h.geometry.outputValid hi)
  · intro l s h e member
    obtain ⟨code, read, write, _⟩ := traceSafe os (key (os := os) l s) h.geometry e member
    exact ⟨code, read, write⟩
  · intro l s t h run
    have status := result l s t _ h run
    exact ⟨run.2.1, status.2.1, status.2.2.1⟩
  · constructor
    · intro l s h
      obtain ⟨t, run, _⟩ := modelExec os l s h
      exact ⟨t, run⟩
    · intro l s h
      let p := key (os := os) l s
      change (trace p).length ≤ 33
      unfold trace
      rw [List.length_map]
      cases route p.bytes <;> decide +kernel
  · intro l s t events h run
    exact (result l s t events h run).2.2.2.2
  · intro l s h
    apply List.filterMap_eq_nil_iff.mpr
    intro e member
    exact if_pos (traceSafe os (key (os := os) l s) h.geometry e member).2.2.2

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.CertSpki.ARM64
