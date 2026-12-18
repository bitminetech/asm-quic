import Proofs.QuicOnStreamFrameRISCV64SegmentText

noncomputable section
namespace Quic.OnStreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.StreamFree.Registered (subinside)


theorem segmentRegs {j : Register} (h : ¬ platformReg j) :
    ¬ Quic.SegmentAdd.RISCV64.platformReg j := by
  intro bad
  apply h
  rcases bad with (tmp|rfl|rfl)|preserved
  · exact .inl (.inl tmp)
  · simp [platformReg,volatileReg]
  · simp [platformReg,volatileReg]
  · exact .inr preserved

theorem segmentReady {m : Bytes} (e : Loaded load a) (lease : SegmentLease a)
    (o : Owned a.input) (k : Inserting a m s)
    (nz : (resolved a.input).offset ≠ 0) (small : a.input.size.stop < StreamRead.streamLimit)
    (ok : creditError a.input = 0#64) (take : Inserts o) (h : CheckedLimits a.input m) :
    Quic.SegmentAdd.RISCV64.Loaded (a.calls.segment)
      (segmentInvoke a s (segmentInput o)) := by
  have g := e.geometry
  have input := segmentAgrees g o nz small ok take h k.view k.frame.2 k.packed
  have geom := segmentGeometry g
  have loc := segmentLocated e.located e.link e.incoming.1
  have binding := k.linked e

  have f := k.frame.1.platform
  let x := segmentInvoke a s (segmentInput o)
  have trans (u) (h : Quic.SegmentAdd.RISCV64.PlatformFrame x u) : PlatformFrame a u :=
    ⟨fun j hj => (f.regs j hj).trans (h.regs j (segmentRegs hj)),
      fun i hi => (f.ram i hi).trans (h.ram i (.inl hi)),fun i hi => h.retains i (f.retains i hi)⟩
  have txt := lease s f
  have wrapper := txt.wrapperCode
  have alloc := txt.calleeCode
  rw [← e.located.segment] at wrapper
  rw [← e.located.heap] at alloc
  refine ⟨rfl,⟨e.link.alloc⟩,loc,geom,input,k.pc,k.sp,k.link,k.state,k.args,k.data,k.output,
    segmentRegisters e k,binding,fun _ hr => e.aligned _ (segmentImage hr),?_,wrapper,alloc,?_,
    fun u h => e.live u (trans u h),?_,
    fun v z n w => e.writeInjective v z n (segmentWrites g w),
    fun v n w => e.writeLinear v n (segmentWrites g w),
    fun v n w i hi => segmentSeparate e w i hi,?_,
    fun u h v n w => e.stores u (trans u h) v n (segmentWrites g w),
    fun u h v w => e.words u (trans u h) v (segmentWrites g w),
    fun u h v w => e.byteStores u (trans u h) v (segmentWrites g w),?_,?_⟩
  · have align := e.aligned (a.b.code .linuxRV) List.mem_cons_self
    change a.b.entry.toNat % 4 = 0 at align
    apply halfword_aligned_of_toNat
    change (a.b.entry + BitVec.ofNat 64 168).toNat % 2 = 0
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  · intro v h
    rcases h with ⟨r,hr,hv⟩|inp|source
    · exact .inl (e.protectedCode _ (.inl ⟨r,segmentImage hr,hv⟩))
    · exact .inr ⟨v,inp,rfl⟩
    · exact .inl (e.protectedData _ source)
  · exact fun u h => e.translation u fun j hj => (f.regs j hj).trans (h j (segmentRegs hj))
  · intro u h v n perm
    apply e.reads u (trans u h)
    refine ⟨perm.1,perm.2.1,?_⟩
    rcases perm.2.2 with inp|source|arena|stk
    · exact .inr (.inr (.inl (subinside (argsArea g).1 inp)))
    · exact .inr (.inr (.inr (.inr source)))
    · exact .inr (.inl arena)
    · exact .inr (.inr (.inl (subinside g.segmentRead stk)))
  · intro u h
    have fetch := (lease u (trans u h)).wrapperFetch
    rw [← e.located.segment] at fetch
    exact fetch
  · intro u h
    have fetch := (lease u (trans u h)).calleeFetch
    rw [← e.located.heap] at fetch
    exact fetch

end Quic.OnStreamFrame.RISCV64
