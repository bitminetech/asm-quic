import Proofs.QuicConnFreeRISCV64ChildStart
import Expected.QuicConnFreeRISCV64Complete
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicConnFreeRISCV64Fetch

noncomputable section
namespace Quic.ConnFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}
variable {m : Bytes} {off i : Nat}
open Quic.StreamFree (shape)
open Quic.HeapAlloc (Heap)

theorem ChildStart.attach (e : Loaded load a) (h : ChildStart a m s)
    (input : StreamFree.Registered.Resources (bytes a s) (childBuffers a s)) :
    Attached a (invoked a s input) := by
  have eq : Quic.StreamFree.RISCV64.buffers (invoked a s input) = streamArgs (buffers a) := h.args e
  have inc := includes (buffers a) e.geometry
  have sz := sizes (buffers a)
  have entry : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  have incoming := @child_binding .linuxRV (buffers a) (streamArgs (buffers a))
    load a.calls _ (fun v n => ∀ i < n, (mapping a s).executable (v + BitVec.ofNat 64 i)) e.geometry e.link e.incoming.1 entry (wrapper_bytes e h.frame.1)
    (fun _ _ _ _ _ => trivial) inc
  have ret := child_return e
  have f := h.frame.1
  have lift : ∀ u, Quic.StreamFree.RISCV64.CallFrame (invoked a s input) u → CallFrame a u := by
    intro u g
    refine ⟨fun r hr => (f.regs _ hr).trans (g.regs _ ?_),fun i hi => (f.ram _ hi).trans
      (g.ram _ hi),fun i hi => g.retains _ (f.retains i hi)⟩
    unfold duringCall at hr
    unfold Quic.StreamFree.RISCV64.duringCall
    exact fun x => hr (x.elim Or.inl (fun y => .inr (.inr y)))
  have wr : ∀ v n, Quic.StreamFree.RISCV64.canWrite (streamArgs (buffers a)) v n →
      canWrite (buffers a) v n :=
    fun _ _ w => ⟨w.1,w.2.1,w.2.2.elim Or.inl (fun j => .inr (subinside inc.stackWrite j))⟩
  have rd : ∀ v n, Quic.StreamFree.RISCV64.canRead (streamArgs (buffers a)) v n →
      canRead (buffers a) v n := by
    rintro v n ⟨w,al,state|arg|stk⟩
    · exact ⟨w,al,.inl state⟩
    · exact ⟨w,al,.inr (.inr (subinside inc.arg arg))⟩
    · exact ⟨w,al,.inr (.inr (subinside inc.stackRead stk))⟩
  have out : Quic.StreamFree.RISCV64.lookupOutput (invoked a s input) = nestedOutput a := by
    unfold Quic.StreamFree.RISCV64.lookupOutput
    rw [eq]; rfl
  have protectedEq : Quic.StreamFree.RISCV64.protectedExceptOutput (invoked a s input) =
      protectedExceptNested a := by
    unfold Quic.StreamFree.RISCV64.protectedExceptOutput
    rw [out]; rfl
  refine ⟨eq,rfl,rfl,rfl,rfl,?_⟩
  refine ⟨rfl,h.pc,h.link.trans (congrArg some ret),h.registers e,e.link.nested,
    by rw [eq]; exact incoming,by rw [eq]; exact (child_stack e).2,
    by rw [eq]; exact (child_stack e).1,⟨e.streamAligned,e.codeAligned.2⟩,?_,?_,?_,?_,
    fun u g => e.live _ (lift u g),fun u g => e.translation _ (lift u g),
    fun u g => e.streamFetch _ (lift u g),fun u g => e.calleeFetch _ (lift u g),
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,e.connAligned,fun u g => e.connFetch _ (lift u g),
    e.indexAligned,fun u g => e.indexFetch _ (lift u g),?_,?_⟩
  · rw [← ret]
    change Sail.BitVec.access ((buffers a).entry + _) 0 = _
    rw [e.entry]
    exact address_aligned e 214 (by decide)
  · intro i hi
    have addr := e.geometry.site .stream (d := i) hi
    have same := f.ram _ (e.codeProtected _ (Part.member .stream _ _) _ addr)
    change a.initial.mem[(a.physical (a.calls.stream.actualEntry + BitVec.ofNat 64 i)).toNat]? =
      s.mem[(a.physical (a.calls.stream.actualEntry + BitVec.ofNat 64 i)).toNat]? at same
    change mappedRead a.physical s (a.calls.stream.actualEntry + BitVec.ofNat 64 i) = _
    unfold mappedRead
    rw [← same]
    exact e.streamCode i hi
  · intro i hi
    have addr := e.geometry.site .heap (d := i) (by rw [sz.heap]; exact hi)
    have same := f.ram _ (e.codeProtected _ (Part.member .heap _ _) _ addr)
    change a.initial.mem[(a.physical (a.calls.nested.send.actualEntry + BitVec.ofNat 64 i)).toNat]? =
      s.mem[(a.physical (a.calls.nested.send.actualEntry + BitVec.ofNat 64 i)).toNat]? at same
    change mappedRead a.physical s (a.calls.nested.send.actualEntry + BitVec.ofNat 64 i) = _
    unfold mappedRead
    rw [← same]
    exact e.calleeCode i hi
  · rw [eq]
    exact fun r hr => e.codeProtected _ (List.mem_cons_of_mem _ hr)
  · rw [eq]; exact fun v q n w => e.writeInjective v q n (wr v n w)
  · rw [eq]; exact fun v n w => e.writeLinear v n (wr v n w)
  · rw [eq]; exact fun v n w => e.writesApart v n (wr v n w)
  · rw [eq]; exact fun u g v n r => e.loads u (lift u g) v n (rd v n r)
  · rw [eq]; exact fun u g v n w => e.stores u (lift u g) v n (wr v n w)
  · rw [protectedEq]
    intro u g
    have ram := e.nestedPlatform _ (lift u g)
    refine ⟨?_,ram.transformLoad,ram.userMode,ram.writeFrom⟩
    intro y v n op agree keep scope
    apply ram.readFrom y v n op agree keep
    unfold Quic.StreamFree.RISCV64.lookupScope at scope
    rw [eq] at scope
    rcases scope with ⟨fetch,len,r,hr,inRegion⟩ | data
    · exact .inl ⟨fetch,len,r,List.mem_cons_of_mem _ hr,inRegion⟩
    · exact .inr data
  · rw [protectedEq]; exact fun u g => e.nestedWordPlatform _ (lift u g)
  · rw [out]; exact fun u g => e.nestedStore _ (lift u g)
  · exact (f.regs .misa (by simp [duringCall,volatileReg,ScratchRegister])).symm.trans e.misa
  · exact (f.regs .senvcfg (by simp [duringCall,volatileReg,ScratchRegister])).symm.trans e.supervisor
  · exact (f.regs .menvcfg (by simp [duringCall,volatileReg,ScratchRegister])).symm.trans e.machine
  · simp only [invoked,e.link.sameSlot]; exact e.slotAligned
  · simp only [invoked,e.link.sameSlot]; exact fun u g => e.slotFetch u (lift u g)

end Quic.ConnFree.RISCV64
