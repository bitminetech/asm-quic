import Proofs.QuicCryptoOutRISCV64TLSFrame
import Proofs.QuicCryptoOutWords

noncomputable section
namespace Quic.CryptoOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.HeapAlloc.RISCV64 (KeepsRegs)
open Quic.TlsAppend (atOffset)

theorem Transfer.body (e : Loaded load a) (k : Transfer a s) (known : KeepsRegs a.initial s)
    (sub : Load .linuxRV) (id : sub.linkedEntry = TlsAppend.linkedEntry .linuxRV)
    (mem : sub.linkedCall ∈ TlsAppend.linkedCalls .linuxRV)
    (entry : sub.actualEntry = atOffset a.calls.append.actualEntry (TlsAppend.prefixSize .linuxRV))
    (call : sub.actualCall = a.calls.append.actualCall) :
    Quic.TlsAppend.RISCV64.Loaded sub (Quic.TlsAppend.RISCV64.afterPrefix a.calls.append (guest a s)) := by
  have g := e.geometry
  have l := e.input.leases g
  have base : sub.actualEntry = a.b.append + 8 := by rw [entry,←e.located.append];rfl
  have ret : TlsAppend.continuation sub = a.b.entry + 142 := by
    unfold TlsAppend.continuation
    rw [call];exact Transfer.resumeAddr e
  have f := k.frame.1.trans (restrictFootprint (tailResident a s))
  have key := k.suffix e sub entry call
  obtain ⟨isa,env,menv,user,_⟩ := e.live _ f.platform
  obtain ⟨bits,_,status,mp,_⟩ := e.translation _ f.platform.regs
  have count : canWrite a.b (a.b.tls a.x) 8 :=
    ⟨.inr (.inr rfl),l.align,.inl l.count⟩
  refine ⟨id,mem,?_,?_,?_,?_,⟨by simp [Quic.TlsAppend.RISCV64.afterPrefix,guest],by simp [Quic.TlsAppend.RISCV64.afterPrefix,guest]⟩,
    ?_,?_,?_,trivial,isa,env,menv,user,⟨bits,status,mp⟩,fun _ h => f.mode e h,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [entry]
    exact read_put _ _ _
  · rw [ret]
    exact (tailResident a s).regs .x1 (by simp [ScratchRegister]) |>.symm.trans k.link
  · intro r hr
    apply known.trans (tailRegs a s) r
    apply e.registers
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · rw [key];exact l.body
  · rw [base,BitVec.toNat_add]
    have align := tlsAlign e
    change (a.b.append.toNat + 8) % 2^64 % 4 = 0
    omega
  · rw [ret,BitVec.toNat_add]
    have align : a.b.entry.toNat % 4 = 0 := e.aligned _ (show a.b.code .linuxRV ∈ _ by simp [Buffers.images])
    change (a.b.entry.toNat + 142) % 2^64 % 2 = 0
    omega
  · have eq : (tailGuest a s).machine.regs.get? .x2 = s.regs.get? .x2 :=
      ((tailResident a s).regs .x2 (by simp [ScratchRegister])).symm
    change (Quic.TlsAppend.RISCV64.reg (tailGuest a s).machine .x2).toNat % 16 = 0
    have sp : Quic.TlsAppend.RISCV64.reg (tailGuest a s).machine .x2 = Quic.TlsAppend.RISCV64.reg s .x2 := by
      unfold Quic.TlsAppend.RISCV64.reg;rw [eq]
    rw [sp,k.spValue,frame_eq];exact g.fp_aligned
  · rw [base]
    intro i hi
    have h := g.bodyAt (i := i) hi
    exact ⟨(immutable e f _ h).trans (e.bodyCode i hi),.inl (e.protectedCode _ (.inl h))⟩
  · rw [base]
    exact fun m h => e.bodyFetch m (f.tlsPlatform h)
  · rw [key]
    intro m h v w ok
    apply tlsRead e (f.tlsPlatform h)
    rcases ok with ⟨rfl,rfl|rfl⟩|⟨rfl,hit⟩
    · exact ⟨.inr (.inr rfl),l.align,.inr (.inr (.inl l.count))⟩
    · have d := g.descriptorCells.1
      exact ⟨.inr (.inr rfl),d.aligned,.inr (.inr (.inr d.read))⟩
    · exact tlsSource a v hit
  · rw [key]
    exact fun m h => e.words m (f.tlsPlatform h) _ count
  · rw [key]
    exact fun m h i hi => e.byteStores m (f.tlsPlatform h) _
      ⟨.inl rfl,Nat.mod_one _,.inl (l.writeAt g hi)⟩
  · rw [key];exact e.writeLinear _ _ count
  · rw [key];exact fun _ hit => tlsUnprotected e (submem l.tls hit)
  · rw [key];exact fun _ hit => tlsInjective e (submem l.tls hit)

theorem Transfer.loaded (e : Loaded load a) (k : Transfer a s) (known : KeepsRegs a.initial s) :
    Quic.TlsAppend.RISCV64.AlignedLoaded a.calls.append (guest a s) := by
  have g := e.geometry
  have l := e.input.leases g
  have f := k.frame.1
  obtain ⟨isa,env,menv,user,_⟩ := e.live _ f.platform
  obtain ⟨bits,_,status,mp,_⟩ := e.translation _ f.platform.regs
  refine ⟨appendLinked e.link,?_,?_,?_,isa,env,menv,user,⟨bits,status,mp⟩,
    fun _ h => f.mode e h,?_,?_,?_,tlsOffsetProtected e k,?_,⟨by simp [guest],by simp [guest]⟩,?_,?_⟩
  · rw [←e.located.append];exact k.pc
  · rw [←e.located.append];exact tlsAlign e
  · intro r hr
    apply known r
    apply e.registers
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl <;> decide
  · rw [←e.located.append]
    intro i hi
    have h := g.prefixAt (i := i) hi
    exact ⟨(immutable e f _ h).trans (e.prefixCode i hi),.inl (e.protectedCode _ (.inl h))⟩
  · rw [←e.located.append]
    exact fun m h => e.prefixFetch m (f.tlsPlatform h)
  · rw [tlsOffset k]
    have d := g.descriptorCells.2.1
    exact fun m h => tlsRead e (f.tlsPlatform h) ⟨.inr (.inr rfl),d.aligned,.inr (.inr (.inr d.read))⟩
  · rw [k.key e];exact l.full
  · rw [k.key e]
    intro i hi
    change OrdinaryRead (mapping a s) s (atOffset (Quic.TlsAppend.RISCV64.reg s .x11) i) 1 (.Load .Data)
    rw [k.msgValue]
    exact (tlsRead e f.platform ⟨.inl rfl,Nat.mod_one _,.inr (.inl (g.sourceAt hi))⟩).1
  · obtain ⟨sub,id,mem,entry,call⟩ := g.subLoad e.link e.located
    exact ⟨sub,entry,call,k.body e known sub id mem entry call⟩

end Quic.CryptoOut.RISCV64
