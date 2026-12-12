import Proofs.QuicDerSigPutARM64Result
import Proofs.QuicDerSigPutBaseline

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Quic.DerSigPut.ARM64
open Arm64
open Quic.Baseline (Address)
open Quic.DerIntPut (Access address address_zero region fits_address slice)
open Quic.Put24.Contract (Load)

private theorem finishSafe {os : OS} {p : Public} (g : Geometry os.profile p imageARM64.length)
    (e : Access) (mem : e ∈ finishTrace p.entry (p.stackBase os.profile) p.dst p.written) : Safe os p e := by
  simp only [finishTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact localSafe g 60 (by decide) (by decide) _ _ (readStackSafe g 40 8 (by decide) (by decide)) trivial
  · exact localSafe g 64 (by decide) (by decide) _ _ (readStackSafe g 48 8 (by decide) (by decide)) trivial
  · exact localSafe g 68 (by decide) (by decide) _ _ trivial trivial
  · exact localSafe g 72 (by decide) (by decide) _ _ (readStackSafe g 24 8 (by decide) (by decide)) trivial
  · exact localSafe g 76 (by decide) (by decide) _ _ trivial trivial
  · have h := fits_address g.valuesValid.2.1 (show 0 < 72 by decide) (show 0+1 ≤ 72 by decide)
    rw [address_zero] at h
    exact localSafe g 80 (by decide) (by decide) _ _ trivial (.inl h)
  · exact localSafe g 84 (by decide) (by decide) _ _ trivial (.inl (fits_address g.valuesValid.2.1 (by decide) (by decide)))
  · exact localSafe g 88 (by decide) (by decide) _ _ trivial trivial
  · exact localSafe g 92 (by decide) (by decide) _ _ (readStackSafe g 32 8 (by decide) (by decide)) trivial
  · have h := fits_address g.valuesValid.2.2 (show 0 < 8 by decide) (show 0+8 ≤ 8 by decide)
    rw [address_zero] at h
    exact localSafe g 96 (by decide) (by decide) _ _ trivial (.inr (.inl h))
  · exact localSafe g 100 (by decide) (by decide) _ _ trivial trivial
  · have h := readStackSafe g 0 16 (by decide) (by decide)
    rw [address_zero] at h
    exact localSafe g 104 (by decide) (by decide) _ _ h trivial
  · exact localSafe g 108 (by decide) (by decide) _ _ trivial trivial

private theorem traceShape (os : OS) (p : Public) :
    traceArm p =
      startTrace p ++ Quic.DerIntPut.traceArm (integerKey os.profile p false 28) ++
      middleTrace p.entry (p.stackBase os.profile) ++
      Quic.DerIntPut.traceArm (integerKey os.profile p true 60) ++
      finishTrace p.entry (p.stackBase os.profile) p.dst p.written := by
  cases os <;> simp only [traceArm, startTrace, middleTrace, finishTrace, address_zero,
    Quic.DerIntPut.sites, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.append_assoc]
  all_goals rfl

private theorem finishStable (s : State) : Stable s (finishState s) :=
  stableSequence s [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] (by decide)

private theorem writeOutput (p : Public) (m : Memory) :
    let r := BitVec.ofNat 64 p.r.bytes
    let s := BitVec.ofNat 64 p.s.bytes
    ((m.write8 p.dst 0x30).write8 (p.dst+1) ((r+s).setWidth 8)).write64 p.written (r+s+2) =
      OutputMemory p m := by
  dsimp only
  unfold OutputMemory
  dsimp only
  have sum : BitVec.ofNat 64 p.r.bytes + BitVec.ofNat 64 p.s.bytes =
      BitVec.ofNat 64 (p.r.bytes + p.s.bytes) := by
    rw [BitVec.ofNat_add]
  have count : BitVec.ofNat 64 (p.r.bytes + p.s.bytes) + 2 =
      BitVec.ofNat 64 (p.r.bytes + p.s.bytes + 2) := by
    change BitVec.ofNat 64 (p.r.bytes + p.s.bytes) + BitVec.ofNat 64 2 = _
    exact (BitVec.ofNat_add _ _).symm
  have length (n : Nat) : (BitVec.ofNat 64 n).setWidth 8 = BitVec.ofNat 8 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    exact Nat.mod_mod_of_dvd _ (by decide)
  rw [sum, length, count, show p.dst + 1 = address p.dst 1 from rfl]

structure Verified {os : OS} (l : Load os.profile) (s t : State) : Prop where
  run : (registered os).run l s (traceArm (key (os := os) l s)) t
  status : t.readReg64 .x0 = 0
  live : t.status = .Running
  frame : Frame s t
  loadedCalls : (registered os).mappedCalls l s (traceArm (key (os := os) l s)) t
  safe : ∀ e ∈ traceArm (key (os := os) l s), Safe os (key (os := os) l s) e
  bounded : (traceArm (key (os := os) l s)).length ≤ 576
  result : ∃ m, PairBytes os (key (os := os) l s) s.mem m ∧ t.mem = OutputMemory (key (os := os) l s) m

theorem witness {os : OS} {l : Load os.profile} {s : State} (e : Loaded os l s) :
    ∃ t, Verified l s t := by
  let p := key (os := os) l s
  obtain ⟨a,b,linked⟩ := e.linked
  let u := prologueState s
  obtain ⟨t, first⟩ := firstCall e linked
  let v := middleState t
  obtain ⟨z, second⟩ := secondCall e linked first
  obtain ⟨ready, sp⟩ := finishReady e linked first second
  let last := finishState z
  obtain ⟨finish, live, pc, sp', fp, lr, status, mem⟩ := finishSegment ready
  have saved := secondSaved e first second
  have dstEq : z.mem.read64 (z.sp+24) = p.dst := by rw [sp]; exact saved.destination
  have cntEq : z.mem.read64 (z.sp+32) = p.written := by rw [sp]; exact saved.count
  have returnedPC : last.pc = Quic.DerIntPut.callReturn l := by
    rw [pc, sp]
    exact saved.lr.trans e.link
  have saveFP : last.readReg64 (.gpr 29) = s.readReg64 (.gpr 29) := by
    rw [fp, sp]
    exact saved.fp
  have saveLR : last.readReg64 .lr = s.readReg64 .lr := by
    rw [lr, sp]
    exact saved.lr
  have restoredSP : last.sp = s.sp := by
    rw [sp', sp]
    cases os <;> change s.sp - 64#64 + 64#64 = s.sp <;> bv_omega
  have stable : Stable s last :=
    (prologueStable s).trans ((Stable.integer first.calleeFrame).trans
      ((middleStable t).trans ((Stable.integer second.calleeFrame).trans (finishStable z))))
  have countR : z.mem.read64 (z.sp+40) = BitVec.ofNat 64 p.r.bytes := by
    rw [sp]
    exact (secondKeptWord e second 40 (by decide)).trans (firstCount e first)
  have countS : z.mem.read64 (z.sp+48) = BitVec.ofNat 64 p.s.bytes := by
    rw [sp]
    exact secondCount e first second
  have outMem : last.mem = OutputMemory p z.mem := by
    rw [mem, dstEq, cntEq, countR, countS]
    exact writeOutput p z.mem
  have rk := first.loaded.geometry
  rw [first.sameKey] at rk
  have sk := second.loaded.geometry
  rw [second.sameKey] at sk
  have hr := Quic.DerIntPut.ARM64.skip_bound a u
  rw [first.sameKey] at hr
  have hs := Quic.DerIntPut.ARM64.skip_bound b v
  rw [second.sameKey] at hs
  have safe (x : Access) (hx : x ∈ traceArm p) : Safe os p x := by
    rw [traceShape os] at hx
    simp only [List.mem_append] at hx
    rcases hx with (((a | b) | c) | d) | f
    · exact prefixSafe e.geometry x a
    · exact innerSafe e.geometry false 28 (scalar_size (Quic.DerIntPut.length_slice _ _ 32)).2.2 hr rk x b
    · exact middleSafe e.geometry x c
    · exact innerSafe e.geometry true 60 (scalar_size (Quic.DerIntPut.length_slice _ _ 32)).2.2 hs sk x d
    · exact finishSafe e.geometry x f
  have isolated (x : Access) (hx : x ∈ traceArm p) : x.pc ≠ Quic.DerIntPut.callReturn l := by
    intro atReturn
    have hx' := (safe x hx).1
    rw [atReturn] at hx'
    rcases hx' with h | h
    · exact e.geometry.returnOutside.1 h
    · exact e.geometry.returnOutside.2 h
  have bounded : (traceArm p).length ≤ 576 := by
    rw [traceShape os]
    simp only [List.length_append]
    have bR := Quic.DerIntPut.ARM64.traceBound _ hr
    have bS := Quic.DerIntPut.ARM64.traceBound _ hs
    change (Quic.DerIntPut.traceArm (integerKey os.profile p false 28)).length ≤ 272 at bR
    change (Quic.DerIntPut.traceArm (integerKey os.profile p true 60)).length ≤ 272 at bS
    have n1 : (startTrace p).length = 7 := rfl
    have n2 : (middleTrace p.entry (p.stackBase os.profile)).length = 8 := rfl
    have n3 : (finishTrace p.entry (p.stackBase os.profile) p.dst p.written).length = 13 := rfl
    rw [n1, n2, n3]
    omega
  rw [dstEq, cntEq, sp] at finish
  have full : Executes l.actualEntry (nestedEntry l) (traceArm p) s last := by
    rw [traceShape os]
    exact append (append (append (append first.prologue first.calleeMachine) second.middle)
      second.calleeMachine) finish
  have calls : MappedCalls l s (traceArm p) last := by
    refine ⟨a, b, u, t, v, z, _, _, _, _, _, linked, traceShape os p, first.prologue,
      first.loaded, first.calleeRun, second.middle, second.loaded, second.calleeRun, finish⟩
  exact ⟨last, ⟨full, returnedPC, isolated⟩, status, live, stable.restore restoredSP saveFP saveLR,
    calls, safe, bounded, ⟨z.mem, pairBytes e first second, outMem⟩⟩

theorem allRuns {os : OS} {l : Load os.profile} {s t : State} {es : List Access}
    (entry : Loaded os l s) (run : (registered os).run l s es t) :
    es = traceArm (key (os := os) l s) ∧ Verified l s t := by
  obtain ⟨z, proof⟩ := witness entry
  obtain ⟨trace, rfl⟩ := unique run.1 proof.run.1 run.2.1 proof.run.2.1 run.2.2 proof.run.2.2
  exact ⟨trace, proof⟩

theorem equal (os : OS) : Quic.Baseline.Equal (requirements (registered os)) := by
  apply completed
  · intro l s t es h run
    exact (allRuns h run).2.status
  · intro l s t es h run
    obtain ⟨m, content, writes⟩ := (allRuns h run).2.result
    have lengths := reference_size (Quic.DerIntPut.length_slice s.mem.read8 (key (os := os) l s).src 64)
    have ⟨count, bytes, unaffected, perms⟩ := memoryResult h content
    refine ⟨lengths.1, lengths.2, ?_, ?_, ?_, ?_⟩
    · change t.mem.read64 _ = _
      rw [writes]
      exact count
    · change slice t.mem.read8 _ _ = _
      rw [writes]
      exact bytes
    · intro a hs hw ht
      change t.mem.read8 a = s.mem.read8 a
      rw [writes]
      exact unaffected a hs hw ht
    · intro a
      change t.mem.perm a = s.mem.perm a
      rw [writes]
      exact perms a
  · intro l s es t h run x hx
    obtain ⟨rfl, proof⟩ := allRuns h run
    have safe := proof.safe x hx
    exact ⟨safe.1, safe.2.1, safe.2.2.1⟩
  · intro l s t es h run
    have proof := (allRuns h run).2
    exact ⟨run.2.1, proof.live, proof.frame⟩
  · constructor
    · intro l s h
      obtain ⟨t, w⟩ := witness h
      exact ⟨_, t, w.run⟩
    · intro l s es t h run
      obtain ⟨rfl, proof⟩ := allRuns h run
      exact proof.bounded
  · intro l s es t h run
    exact (allRuns h run).1
  · intro l s es t h run
    obtain ⟨rfl, proof⟩ := allRuns h run
    exact proof.loadedCalls
  · intro l s es t h run
    obtain ⟨rfl, proof⟩ := allRuns h run
    apply List.filterMap_eq_nil_iff.mpr
    intro x hx
    exact if_pos (proof.safe x hx).2.2.2

theorem linux_equal : LinuxExpected := equal .linux
theorem windows_equal : WindowsExpected := equal .windows
theorem macos_equal : MacosExpected := equal .macos

end Quic.DerSigPut.ARM64
