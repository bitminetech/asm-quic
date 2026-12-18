import Proofs.QuicOnStreamFrameRISCV64LimitPublic
import Expected.QuicOnStreamFrameRISCV64LimitLease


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

variable {m : Bytes}

theorem limitWritable (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0)
    (v : Address) (hv : v ∈ Quic.RxLimits.RISCV64.writeAddresses (limitBuffers a.input .linuxRV)) :
    canWrite a.b v 8 ∧ v.toNat + 8 ≤ 2^64 := by
  have g := e.geometry
  have arena (x : Address) (cell : LimitCell a.b.arena x) :
      canWrite a.b x 8 ∧ x.toNat + 8 ≤ 2^64 :=
    ⟨⟨.inr (.inr rfl),cell.align,.inr (.inl cell.hit)⟩,cell.fit⟩
  simp only [Quic.RxLimits.RISCV64.writeAddresses,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact arena _ (streamCell a.input g nz 320 (by decide))
  · exact arena _ (streamCell a.input g nz 328 (by decide))
  · exact arena _ (ownerCell a.input g nz 2136 (by decide))
  · exact ⟨⟨.inr (.inr rfl),g.outputAlign,.inl g.answerWords.1⟩,subvalid g.answer g.answerWords.1⟩

theorem limitReadable (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0)
    (v : Address) (hv : v ∈ Quic.RxLimits.RISCV64.readAddresses (limitBuffers a.input .linuxRV)) :
    canRead a.b v 8 := by
  have g := e.geometry
  have arena (x : Address) (cell : LimitCell a.b.arena x) : canRead a.b x 8 :=
    ⟨.inr (.inr rfl),cell.align,.inr (.inl cell.hit)⟩
  have input (x : Address) (cell : LimitCell (a.b.stack .linuxRV) x) : canRead a.b x 8 :=
    ⟨.inr (.inr rfl),cell.align,.inr (.inr (.inl cell.hit))⟩
  simp only [Quic.RxLimits.RISCV64.readAddresses,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact input _ (inputCell a.input g nz 0 (by decide))
  · exact input _ (inputCell a.input g nz 8 (by decide))
  · exact arena _ (streamCell a.input g nz 320 (by decide))
  · exact arena _ (streamCell a.input g nz 328 (by decide))
  · exact arena _ (streamCell a.input g nz 336 (by decide))
  · exact arena _ (ownerCell a.input g nz 2128 (by decide))
  · exact arena _ (ownerCell a.input g nz 2136 (by decide))

theorem limitLoaded (e : Loaded load a) (lease : LimitLease a) (k : Limiting a m s)
    (nz : (resolved a.input).offset ≠ 0)
    (same : PeerStream.Registered.Agree a.b.extent (view m a.b.state) (resolved a.input).arena) :
    Quic.RxLimits.RISCV64.Loaded a.calls.limits (limitGuest a s) := by
  have g := e.geometry
  have pub := limitPublic e k nz same
  have f := k.frame.1.platform
  have back := limitReturn e.located e.link e.incoming.1
  obtain ⟨misa,supervisor,config,mode,_⟩ := e.live _ f
  obtain ⟨val,_,status,mprv,_⟩ := e.translation _ f.regs
  refine ⟨limitIdentity e.link,by rw [pub]; exact limitGeometry a.input g nz,
    k.pc.trans (congrArg some e.located.limits),k.link.trans (congrArg some back.symm),
    k.sp,k.slot,k.owner,k.receive,k.dest,mode,⟨val,status,mprv⟩,?_,misa,supervisor,config,
    e.located.limits ▸ limit_aligned e,g.child_aligned,?_,trivial,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t h
    obtain ⟨_,v,_,_,ok⟩ := e.translation t
      (fun r hr => (f.regs r hr).trans (h r (fun scratch => hr (.inl (.inl scratch)))))
    exact ⟨v,ok⟩
  · rw [back]
    have align := e.aligned (a.b.code .linuxRV) List.mem_cons_self
    change a.b.entry.toNat % 4 = 0 at align
    change (a.b.entry + BitVec.ofNat 64 116).toNat % 2 = 0
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  · rw [pub,back]; exact limitOutside g
  · rw [← e.located.limits]
    exact lease.fetch s f
  · exact fun u hu v hv => lease.read s f u hu v (limitReadable e nz v hv)
  · exact fun u hu v hv => lease.write s f u hu v (limitWritable e nz v hv).1
  · intros; rfl
  · exact fun v hv => e.writeLinear v 8 (limitWritable e nz v hv).1
  · intro v hv j hj
    have ok := (limitWritable e nz v hv).1
    have away := e.writesApart v 8 ok j hj
    rw [e.writeLinear v 8 ok j hj] at away
    exact away
  · intro v hv x away j hj eq
    obtain ⟨ok,fit⟩ := limitWritable e nz v hv
    have addr := e.writeInjective v x 8 ok j hj ((e.writeLinear v 8 ok j hj).trans eq.symm)
    apply away
    rw [← addr]
    simp only [Region.Contains,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega

end Quic.OnStreamFrame.RISCV64
