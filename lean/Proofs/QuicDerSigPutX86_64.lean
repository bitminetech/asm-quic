import Proofs.QuicDerSigPutX86_64Frame
import Proofs.QuicDerSigPutX86_64Trace
import Proofs.QuicDerSigPutX86_64Result
import Proofs.QuicDerSigPutBaseline

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Quic.DerSigPut.X86_64
open X86
open Quic.Baseline (Address)
open Quic.DerIntPut (Access address address_zero region fits_address slice)
open Quic.Put24.Contract (Load)
open Quic.DerIntPut.X86_64 (ByteFrame)
open Quic.DerIntPut (callReturn)


private theorem traceShape (os : OS) (p : Public) :
    traceX86 p =
      startTrace p.entry (p.stackBase os.profile) ++ Quic.DerIntPut.traceX86 (integerKey os.profile p false 32) ++
      middleTrace p.entry (p.stackBase os.profile) ++
      Quic.DerIntPut.traceX86 (integerKey os.profile p true 65) ++
      finishTrace p.entry (p.stackBase os.profile) p.dst p.written := by
  cases os <;> simp only [traceX86, startTrace, middleTrace, finishTrace, address_zero,
    List.cons_append, List.nil_append,
    List.append_assoc]
  all_goals rfl

private theorem writeOutput (p : Public) (m : Mem) :
    let r := BitVec.ofNat 64 p.r.bytes
    let s := BitVec.ofNat 64 p.s.bytes
    ((m.writeSize .b p.dst 0x30).writeSize .b (p.dst+1) ((r+s) &&& 255)).writeSize .q p.written (r+s+2) =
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
  rw [sum, count, show p.dst + 1 = address p.dst 1 from rfl]

structure Verified {os : OS} (l : Load os.profile) (s t : Guest) : Prop where
  run : (registered os).run l s (traceX86 (key (os := os) l s)) t
  status : t.cpu.regs.rax = 0
  live : t.cpu.ms = none
  sp : t.cpu.regs.rsp = s.cpu.regs.rsp + 8
  frame : Frame s.cpu t.cpu
  loadedCalls : (registered os).mappedCalls l s (traceX86 (key (os := os) l s)) t
  safe : ∀ e ∈ traceX86 (key (os := os) l s), Safe os (key (os := os) l s) e
  bounded : (traceX86 (key (os := os) l s)).length ≤ 576
  result : ∃ m, PairBytes os (key (os := os) l s) s.cpu.mem m ∧ t.cpu.mem = OutputMemory (key (os := os) l s) m

theorem witness {os : OS} {l : Load os.profile} {s : Guest} (e : Loaded os l s) :
    ∃ t, Verified l s t := by
  let p := key (os := os) l s
  obtain ⟨a,b,linked⟩ := e.linked
  let u := prologueState l.actualEntry s.cpu
  have start := prologueSegment e
  obtain ⟨t, first⟩ := firstCall e linked
  let v := middleState l.actualEntry t.cpu
  obtain ⟨mid, z, second⟩ := secondCall e linked first
  obtain ⟨_, d, c, n⟩ := firstWords e first
  obtain ⟨ready, dstEq, cntEq, ret, countR⟩ := finishReady e linked start first mid second d c
  let last : Guest := { s with cpu := finishState l.actualEntry z.cpu }
  obtain ⟨finish, live, pc, sp, status, mem⟩ := finishSegment ready
  have restoredSP : last.cpu.regs.rsp = s.cpu.regs.rsp + 8 := by
    rw [sp]
    cases os <;> change s.cpu.regs.rsp - 48#64 + 56#64 = s.cpu.regs.rsp + 8 <;> bv_omega
  have stable : Frame s.cpu last.cpu :=
    (prologueStable _ s.cpu).trans ((Frame.integer first.frame).trans
      ((middleStable _ t.cpu).trans ((Frame.integer second.frame).trans (finishStable _ z.cpu))))
  have startFrame := prologueFrame e
  have countS := secondCount e second (preSecondFrame e first mid startFrame)
  have outMem : last.cpu.mem = OutputMemory p z.cpu.mem := by
    change (finishState l.actualEntry z.cpu).mem = _
    rw [mem, dstEq, cntEq, countR.trans n, countS]
    exact writeOutput p z.cpu.mem
  have rk := first.loaded.geometry
  rw [first.sameKey] at rk
  have sk := second.loaded.geometry
  rw [second.sameKey] at sk
  have hr := Quic.DerIntPut.X86_64.skip_bound a u
  rw [first.sameKey] at hr
  have hs := Quic.DerIntPut.X86_64.skip_bound b v
  rw [second.sameKey] at hs
  have safe (x : Access) (hx : x ∈ traceX86 p) : Safe os p x := by
    rw [traceShape os] at hx
    simp only [List.mem_append] at hx
    rcases hx with (((a | b) | c) | d) | f
    · exact prefixSafe e.geometry x a
    · exact innerSafe e.geometry false 32 (scalar_size (Quic.DerIntPut.length_slice _ _ 32)).2.2 hr rk x b
    · exact middleSafe e.geometry x c
    · exact innerSafe e.geometry true 65 (scalar_size (Quic.DerIntPut.length_slice _ _ 32)).2.2 hs sk x d
    · exact finishSafe e.geometry x f
  have isolated (x : Access) (hx : x ∈ traceX86 p) : x.pc ≠ Quic.DerIntPut.callReturn l := by
    intro atReturn
    have hx' := (safe x hx).1
    rw [atReturn] at hx'
    rcases hx' with h | h
    · exact e.geometry.returnOutside.1 h
    · exact e.geometry.returnOutside.2 h
  have bounded : (traceX86 p).length ≤ 576 := by
    rw [traceShape os]
    simp only [List.length_append]
    have bR := Quic.DerIntPut.X86_64.traceBound _ hr
    have bS := Quic.DerIntPut.X86_64.traceBound _ hs
    change (Quic.DerIntPut.traceX86 (integerKey os.profile p false 32)).length ≤ 273 at bR
    change (Quic.DerIntPut.traceX86 (integerKey os.profile p true 65)).length ≤ 273 at bS
    have n1 : (startTrace p.entry (p.stackBase os.profile)).length = 7 := rfl
    have n2 : (middleTrace p.entry (p.stackBase os.profile)).length = 7 := rfl
    have n3 : (finishTrace p.entry (p.stackBase os.profile) p.dst p.written).length = 11 := rfl
    rw [n1, n2, n3]
    omega
  rw [dstEq, cntEq] at finish
  have full : Executes l.actualEntry (nestedEntry l) (traceX86 p) s.cpu last.cpu := by
    rw [traceShape os]
    exact append (append (append (append start.run first.lifted) mid.run) second.lifted) finish
  have calls : MappedCalls l s (traceX86 p) last := by
    refine ⟨a, b, integerGuest s u, t, integerGuest s v, z, _, _, _, _, _, linked,
      traceShape os p, start.run, first.loaded, first.run, mid.run, second.loaded, second.run,
      finish, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  have stackOnly : ByteFrame (fun a => (p.stackWritable os.profile).Contains a) s.cpu.mem u.mem :=
    by cases os <;> exact start.frameMemory
  exact ⟨last, ⟨full, pc.trans ret, isolated, rfl⟩, status, live, restoredSP, stable,
    calls, safe, bounded, ⟨z.cpu.mem, pairBytes e first second startFrame stackOnly mid, outMem⟩⟩

theorem allRuns {os : OS} {l : Load os.profile} {s t : Guest} {es : List Access}
    (entry : Loaded os l s) (run : (registered os).run l s es t) :
    es = traceX86 (key (os := os) l s) ∧ Verified l s t := by
  obtain ⟨z, proof⟩ := witness entry
  obtain ⟨trace, final⟩ := unique run.1 proof.run.1 run.2.1 proof.run.2.1 run.2.2.1 proof.run.2.2.1
  have states : t = z := run.2.2.2.trans
    ((congrArg (fun cpu : Cpu => {s with cpu := cpu}) final).trans proof.run.2.2.2.symm)
  exact ⟨trace, states.symm ▸ proof⟩

theorem equal (os : OS) : Quic.Baseline.Equal (requirements (registered os)) := by
  apply completed
  · intro l s t es h run
    exact (allRuns h run).2.status
  · intro l s t es h run
    obtain ⟨m, content, writes⟩ := (allRuns h run).2.result
    have lengths := reference_size (Quic.DerIntPut.length_slice s.cpu.mem.read (key (os := os) l s).src 64)
    have ⟨count, bytes, unaffected⟩ := memoryResult h content
    refine ⟨lengths.1, lengths.2, ?_, ?_, ?_, ?_⟩
    · change t.cpu.mem.readSize .q _ = _
      rw [writes]
      exact count
    · change slice t.cpu.mem.read _ _ = _
      rw [writes]
      exact bytes
    · intro a hs hw ht
      change t.cpu.mem.read a = s.cpu.mem.read a
      rw [writes]
      exact unaffected a hs hw ht
    · rw [run.2.2.2]
      exact ⟨rfl, rfl, rfl⟩
  · intro l s es t h run x hx
    obtain ⟨rfl, proof⟩ := allRuns h run
    have safe := proof.safe x hx
    exact ⟨safe.1, safe.2.1, safe.2.2.1⟩
  · intro l s t es h run
    have proof := (allRuns h run).2
    exact ⟨run.2.1, proof.live, proof.sp, proof.frame⟩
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

end Quic.DerSigPut.X86_64
