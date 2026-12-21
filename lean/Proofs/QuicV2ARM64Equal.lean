import Proofs.QuicV2ARM64Close
import Proofs.QuicVgetARM64Baseline

namespace Quic.V2.ARM64
open Arm64 hiding TraceEvent
open Quic.Vget (TraceEvent Apart relativeAddress wireBytes width)
open Quic.Vget.ARM64 (OS Fetched Entry expectedTrace)
open Registered (Public)

set_option maxHeartbeats 2800000
set_option maxRecDepth 6400
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Call os} {t : State}

theorem afterFirst (e : Initial a t) (fitsFirst : fits a.key.extent a.key.first) :
    ∃ u, Route a.l.actualEntry t (restPlan a.key)
      (if fits a.key.extent a.key.first ∧ a.key.first < a.key.extent.toNat
       then [a.key.base + 144] else []) u ∧ Final a u := by
  obtain ⟨x,ref⟩ := Decode.success (n := wireExtent a.s) (f := a.s.mem.read8) (a := entryWire a.s) fitsFirst
  change Quic.Vget.reference a.bytes = .ok (a.key.first,x,a.bytes.drop a.key.first) at ref
  obtain ⟨status,mem⟩ := e.read
  rw [ref] at status mem
  dsimp only at status mem
  have work : Work a.s t.mem := mem.symm ▸ (workStart a.s).pair _ _
  have reject := work.reject e.stack e.running
  have dispatch : DispatchEntry a.l.actualEntry t := by
    refine ⟨e.pc,e.running,status,reject.stackAligned,reject.image,?_,?_⟩
    · rw [e.stack];exact work.read (a.read 112 (by decide))
    · rw [e.stack];exact work.read (a.read 120 (by decide))
  obtain ⟨width,val,_⟩ := readPair (frameMemory a.s) (frameBase a.s) (BitVec.ofNat 64 a.key.first)
    (BitVec.ofNat 64 x)
  have ptr : secondCursor t = cursor a.key := by rw [secondCursor,firstWidth,mem,e.stack,width,e.wire];rfl
  have endPtr : wireEnd t = a.key.wire + a.key.extent := e.endPtr
  have test : (secondCursor t).toNat < (wireEnd t).toNat ↔ a.key.first < a.key.extent.toNat := by
    rw [ptr,endPtr,a.endNat,a.cursorNat fitsFirst.2]
    omega
  have testPlan : dispatchTrace a.l.actualEntry t = testTrace a.key.base (sp a.key) := by
    simp only [dispatchTrace,testTrace,e.stack];rfl
  rw [restPlan,if_pos fitsFirst]
  by_cases more : a.key.first < a.key.extent.toNat
  · rw [if_pos more,if_pos (And.intro fitsFirst more)]
    obtain ⟨s,stable,path,pc,run,stack,memory,src,last,r22,regs⟩ := dispatch_fetched _ _ dispatch
    rw [testPlan] at path
    have ready : Ready a x s := by
      refine ⟨more,ref,pc.trans (if_pos (test.mpr more)),run,stack.trans e.stack,
        stable.trans e.stable,memory.symm ▸ work,src.trans ptr,last.trans endPtr,
        (regs 19 (by decide) (by decide)).trans e.wire,(regs 21 (by decide) (by decide)).trans e.out,?_⟩
      rw [r22,firstResult,mem,e.stack,val]
    obtain ⟨u,tail,final⟩ := finish ready
    exact ⟨u,(Route.body path).append tail,final⟩
  · rw [if_neg more,if_neg (fun h => more h.2)]
    obtain ⟨u,stable,path,ret⟩ := dispatch_empty_fetched _ _ dispatch
      (Nat.le_of_not_lt (fun h => more (test.mp h))) reject.saves
    rw [testPlan,e.stack] at path
    have len : a.bytes.length = a.key.extent.toNat := by
      simp [Call.bytes,wireBytes,Call.key,originalKey,Registered.publicKey]
    have empty : a.bytes.drop a.key.first = [] := List.drop_eq_nil_of_le (by rw [len];omega)
    have bad := Decode.failed_second ref (by rw [empty];rfl)
    exact ⟨u,.body path,rejected a work e.stack (stable.trans e.stable) ret bad⟩

theorem realize (a : Call os) :
    ∃ t, Registered.Witness (model os) a t (plan a.key) ∧ Final a t := by
  obtain ⟨t,e⟩ := initial a
  by_cases good : fits a.key.extent a.key.first
  · obtain ⟨u,path,final⟩ := afterFirst e good
    exact ⟨u,witness a (e.route.append path) final,final⟩
  · have ref : Quic.Vget.reference a.bytes = .error 2 :=
      Decode.failure (n := wireExtent a.s) (f := a.s.mem.read8) (a := entryWire a.s) good
    obtain ⟨status,mem⟩ := e.read
    rw [ref] at status mem
    dsimp only at status mem
    have work : Work a.s t.mem := mem.symm ▸ workStart a.s
    obtain ⟨u,stable,path,ret⟩ := reject_fetched _ _ (work.reject e.stack e.running) e.pc status
    rw [e.stack] at path
    have final := rejected a work e.stack (stable.trans e.stable) ret (Decode.failed_first ref)
    refine ⟨u,witness a ?_ final,final⟩
    rw [plan,links,restPlan,if_neg good,if_neg (fun h => good h.1)]
    exact e.route.append (.body path)

theorem returnedAccess (a : Call os) (first : Registered.Returned (model os) a t) :
    t.mem.perm = a.s.mem.perm ∧ ∀ p n, a.s.mem.canRead p n = true → t.mem.canRead p n = true := by
  obtain ⟨u,w,d⟩ := realize a
  have eq : u = t := Quic.SetLossTimer.RFC9002.First.unique w.first first
  subst t
  exact ⟨d.perm,d.read⟩

theorem total (os : OS) : Registered.Total (model os) := by
  intro raw
  obtain ⟨t,w,_⟩ := realize (os := os) raw
  exact ⟨t,_,w⟩

#print axioms returnedAccess

theorem linux_equal : LinuxExpected :=
  Registered.complete (model .linux) Quic.Vget.ARM64.linux_equal (total .linux)
theorem macos_equal : MacosExpected :=
  Registered.complete (model .macos) Quic.Vget.ARM64.macos_equal (total .macos)
theorem windows_equal : WindowsExpected :=
  Registered.complete (model .windows) Quic.Vget.ARM64.windows_equal (total .windows)

#print axioms linux_equal
#print axioms macos_equal
#print axioms windows_equal

end Quic.V2.ARM64
