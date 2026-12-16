import Proofs.RISCV64ResidentWord
import Proofs.QuicDerIntGetRISCV64Return

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.DerIntGet.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

def OutputModel {l s} (h : Loaded l s) (m : RAMMachine) : Prop :=
  match path (key l s) with
  | .needNext | .needMagnitude => liveByte s m = liveByte s s.machine
  | .accepted _ => PublishedBytes h m
      (patchNext l s s.machine (BitVec.ofNat 64 (key l s).endOffset)) 32
  | _ => liveByte s m = liveByte s (patchNext l s s.machine 0)

structure Witness {l s} (h : Loaded l s) (t : Guest) : Prop where
  run : registered.run l s (traceRV (key l s)) t
  frame : Frame s t
  nextPC : t.machine.regs.get? .nextPC = some (callReturn l)
  status : (reg t.machine .x10).toNat = (plannedResult (key l s)).1
  output : OutputModel h t.machine

theorem witnessFromPrefix {l s} (h : Loaded l s)
    (verified :
    let p := key l s
    let route := path p
    ∃ f, Block l s s.machine ((prefixSites route).map (prefixEvent p)) (publishSite route) f ∧
      f .x12 = p.next ∧ f .x13 = p.magnitude ∧
      (∀ sign, route = .accepted sign →
        f .x10 = address p.input (p.start+2) ∧ f .x14 = BitVec.ofNat 64 p.start ∧
          f .x16 = BitVec.ofNat 64 p.lengthOctet)) :
    ∃ t, Witness h t := by
  let p := key l s
  obtain ⟨f, prefixRun, ptrNext, ptrMag, good⟩ := verified
  obtain ⟨m, pre, loc, preMem, preCtrl⟩ := prefixRun.finished
  change Located l s m (publishSite (path p)) f at loc
  change Executes ((prefixSites (path p)).map (prefixEvent p)) s.machine m at pre
  have avoid (e : Access) (he : e ∈ traceRV p) : e.pc ≠ callReturn l := by
    obtain ⟨⟨i, inside, eq⟩, _, _⟩ := traceSafe h.geometry e he
    intro back
    apply h.geometry.returnOutside
    have eq' : p.continuation = address p.entry i := back.symm.trans eq
    rw [eq']
    exact contains_of_index _ h.geometry.codeValid (siteBound inside)
  have build {t : RAMMachine} (run : Executes (traceRV p) s.machine t)
      (pc : t.regs.get? .PC = some (callReturn l)) (next : t.regs.get? .nextPC = some (callReturn l))
      (fr : ResidentFrame s.footprint s.machine t) (ctrl : {t with regs := s.machine.regs, mem := s.machine.mem} = s.machine)
      (stat : (reg t .x10).toNat = (plannedResult p).1) (out : OutputModel h t) :
      ∃ t, Witness h t :=
    ⟨{s with machine := t}, ⟨rfl, run, pc, avoid⟩, ⟨fr, ctrl, rfl⟩, next, stat, out⟩
  have accepted {sign : Bool} (ok : path p = .accepted sign) : ∃ t, Witness h t := by
    have loc136 : Located l s m 136 f := by simpa [ok, publishSite] using loc
    obtain ⟨val10, val14, val16⟩ := good sign ok
    obtain ⟨a, r, ste, locA, a10, a13, a15, a16, data, ac⟩ :=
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
    obtain ⟨b, q, zr, locB, b10, b13, b16, dataB, bc⟩ :=
      zeroLoop h p rfl mf zBound before p.zeroCount 0 (by omega) locA
        (by simpa [address_zero] using a13) a15 data'
    obtain ⟨c, u, cr, locC, dataC, cc⟩ :=
      copyLoop h p rfl mf total (by rw [copyEnd]; exact Nat.le_trans endBound h.geometry.declaredInput)
        before p.copyCount 0 (by omega)
        (by simpa [Nat.ne_of_gt pos] using locB)
        (by simpa [b10] using a10) (by simpa using b13)
        (b16.trans a16) (by simpa using dataB)
    obtain ⟨t, tail, pc, np, fr, stat, mt, tc⟩ := finish h locC (.inr (.inr rfl))
    apply build (t := t) ?_ pc np fr (overrideControl preCtrl (overrideControl ac (overrideControl bc (overrideControl cc tc)))) ?_ ?_
    · change Executes ((prefixSites (path p)).map (prefixEvent p)) s.machine m at pre
      simpa [traceRV, ok, List.append_assoc] using pre.append (ste.append (zr.append (cr.append tail)))
    · simpa [plannedResult, ok] using stat
    · unfold OutputModel
      rw [show path (key l s) = .accepted sign from ok]
      change PublishedBytes h t before 32
      refine ⟨fun i hi => ?_, fun q hq => ?_⟩
      · rw [liveEqual mt]; exact dataC.1 i hi
      · rw [liveEqual mt]; exact dataC.2 q hq
  have shortage (at236 : publishSite (path p) = 236)
      (tailTrace : traceRV p = (prefixSites (path p)).map (prefixEvent p) ++ finishTrace p 236)
      (status : (plannedResult p).1 = 1)
      (out : ∀ t, liveByte s t = liveByte s s.machine → OutputModel h t) :
      ∃ t, Witness h t := by
    obtain ⟨t, tail, pc, np, fr, stat, mt, tc⟩ := finish h (at236 ▸ loc) (.inl rfl)
    apply build (t := t) ?_ pc np fr (overrideControl preCtrl tc) (by rw [status]; simpa using stat) (out _ (liveEqual (mt.trans preMem)))
    rw [tailTrace]
    exact pre.append tail
  have reject (at224 : publishSite (path p) = 224) (cap : 8 ≤ p.nextCapacity)
      (tailTrace : traceRV p = (prefixSites (path p)).map (prefixEvent p) ++ rejectTrace p)
      (status : (plannedResult p).1 = 0)
      (out : ∀ t, liveByte s t = liveByte s (patchNext l s s.machine 0) → OutputModel h t) :
      ∃ t, Witness h t := by
    have a224 : Located l s m 224 f := at224 ▸ loc
    obtain ⟨a, store, locA, data, ac⟩ :=
      (a224.storeNext h none .rejection (Nat.le_trans cap h.geometry.declaredNext) ptrNext).finished
    obtain ⟨t, tail, pc, np, fr, stat, mt, tc⟩ := finish h locA (.inr (.inl rfl))
    apply build (t := t) ?_ pc np fr (overrideControl preCtrl (overrideControl ac tc)) ?_ ?_
    · rw [tailTrace]
      exact pre.append (store.append tail)
    · rw [status]; simpa using stat
    · apply out
      rw [liveEqual mt, data]
      unfold liveByte patchNext
      rw [patchWord_mem_congr preMem]
      rfl
  cases eq : path p with
  | accepted sign => exact accepted eq
  | needNext | needMagnitude =>
    apply shortage (by simp [eq, publishSite]) (by simp [traceRV, eq]) (by simp [plannedResult, eq])
    intro t read
    simpa [OutputModel, show path (key l s) = _ from eq] using read
  | _ =>
    apply reject (by simp [eq, publishSite]) (path_next p (by simp [eq, Path.writesNext]))
      (by simp [traceRV, eq]) (by simp [plannedResult, eq])
    intro t read
    simpa [OutputModel, show path (key l s) = _ from eq] using read

end Quic.DerIntGet.RISCV64
