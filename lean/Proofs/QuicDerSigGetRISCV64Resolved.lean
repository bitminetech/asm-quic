import Proofs.QuicDerIntGetRISCV64

set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000

noncomputable section
namespace Quic.DerIntGet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

private theorem finishResolved {l s m i f} (h : Loaded l s) (a : Located l s m i f)
    (short : i = 236 ∨ i = 228 ∨ i = 216) :
    ∃ t f', Executes (finishTrace (key l s) i) m t ∧
      t.regs.get? .PC = some (callReturn l) ∧ Resolved t f' := by
  rcases short with rfl | rfl | rfl
  · obtain ⟨u, run, loc, _, _⟩ := (a.add h .x10 none 1 .i236 (by decide)).finished
    exact ⟨setPCs u (callReturn l), _, run.append (stepReturn h (.inr (.inr rfl)) loc.frame loc.pc),
      atSetPCs _ _, loc.regs.setPCs _⟩
  · obtain ⟨u, run, loc, _, _⟩ := (a.add h .x10 none 0 .i228 (by decide)).finished
    exact ⟨setPCs u (callReturn l), _, run.append (stepReturn h (.inr (.inl rfl)) loc.frame loc.pc),
      atSetPCs _ _, loc.regs.setPCs _⟩
  · obtain ⟨u, run, loc, _, _⟩ := (a.add h .x10 none 0 .i216 (by decide)).finished
    exact ⟨setPCs u (callReturn l), _, run.append (stepReturn h (.inl rfl) loc.frame loc.pc),
      atSetPCs _ _, loc.regs.setPCs _⟩

theorem witnessResolved {l s t} (h : Loaded l s) (w : Witness h t) :
    ∃ f, Resolved t.machine f := by
  let p := key l s
  obtain ⟨f, prefixRun, ptrNext, ptrMag, good⟩ := verifyPrefix h
  obtain ⟨m, pre, loc, preMem, _⟩ := prefixRun.finished
  change Located l s m (publishSite (path p)) f at loc
  change Executes ((prefixSites (path p)).map (prefixEvent p)) s.machine m at pre
  have same {u f'} (run : Executes (traceRV p) s.machine u)
      (pc : u.regs.get? .PC = some (callReturn l)) (regs : Resolved u f') :
      ∃ f, Resolved t.machine f := by
    obtain ⟨_, after⟩ := w.run.2.1.unique run w.run.2.2.1 pc w.run.2.2.2 w.run.2.2.2
    exact ⟨f', after.symm ▸ regs⟩
  have accepted {sign : Bool} (ok : path p = .accepted sign) : ∃ f, Resolved t.machine f := by
    have loc136 : Located l s m 136 f := by simpa [ok, publishSite] using loc
    obtain ⟨val10, val14, val16⟩ := good sign ok
    obtain ⟨a, _, ste, locA, a10, a13, a15, a16, data, _⟩ :=
      setup h loc136 p rfl sign ok val10 ptrNext ptrMag val14 val16
    obtain ⟨_, mag, pos, _, total, copyEnd, endBound⟩ := path_accept p sign ok
    have mf := Nat.le_trans mag h.geometry.declaredMagnitude
    have zBound : p.zeroCount ≤ 32 := by omega
    let before := patchNext l s s.machine (BitVec.ofNat 64 p.endOffset)
    have data' : PublishedBytes h a before 0 := by
      apply setupBytes
      rw [data]
      unfold before liveByte patchNext
      rw [patchWord_mem_congr preMem]
    obtain ⟨b, _, zr, locB, b10, b13, b16, dataB, _⟩ :=
      zeroLoop h p rfl mf zBound before p.zeroCount 0 (by omega) locA
        (by simpa [address_zero] using a13) a15 data'
    obtain ⟨c, _, cr, locC, _, _⟩ :=
      copyLoop h p rfl mf total (by rw [copyEnd]; exact Nat.le_trans endBound h.geometry.declaredInput)
        before p.copyCount 0 (by omega)
        (by simpa [Nat.ne_of_gt pos] using locB)
        (by simpa [b10] using a10) (by simpa using b13)
        (b16.trans a16) (by simpa using dataB)
    obtain ⟨u, q, tail, pc, resolved⟩ := finishResolved h locC (.inr (.inr rfl))
    apply same (u := u) (f' := q) _ pc resolved
    simpa [traceRV, ok, List.append_assoc] using pre.append (ste.append (zr.append (cr.append tail)))
  have shortage (at236 : publishSite (path p) = 236)
      (tailTrace : traceRV p = (prefixSites (path p)).map (prefixEvent p) ++ finishTrace p 236) :
      ∃ f, Resolved t.machine f := by
    obtain ⟨u, q, tail, pc, resolved⟩ := finishResolved h (at236 ▸ loc) (.inl rfl)
    apply same (u := u) (f' := q) _ pc resolved
    rw [tailTrace]
    exact pre.append tail
  have reject (at224 : publishSite (path p) = 224) (cap : 8 ≤ p.nextCapacity)
      (tailTrace : traceRV p = (prefixSites (path p)).map (prefixEvent p) ++ rejectTrace p) :
      ∃ f, Resolved t.machine f := by
    have a224 : Located l s m 224 f := at224 ▸ loc
    obtain ⟨_, store, locA, _, _⟩ :=
      (a224.storeNext h none .rejection (Nat.le_trans cap h.geometry.declaredNext) ptrNext).finished
    obtain ⟨u, q, tail, pc, resolved⟩ := finishResolved h locA (.inr (.inl rfl))
    apply same (u := u) (f' := q) _ pc resolved
    rw [tailTrace]
    exact pre.append (store.append tail)
  cases eq : path p with
  | accepted sign => exact accepted eq
  | needNext | needMagnitude => exact shortage (by simp [eq, publishSite]) (by simp [traceRV, eq])
  | _ =>
    exact reject (by simp [eq, publishSite]) (path_next p (by simp [eq, Path.writesNext]))
      (by simp [traceRV, eq])

end Quic.DerIntGet.RISCV64
