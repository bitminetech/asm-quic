import Proofs.QuicOnStopSendingRISCV64Args


noncomputable section
namespace Quic.OnStopSending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStopSending.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem dropReady (e : Loaded load a) (lease : DropLease a)
    (k : Dropping a s) (q : InputAt a s) :
    Quic.StreamDrop.RISCV64.Ready (dropCall a s q).caller (dropCall a s q) := by
  obtain ⟨acc,incoming,setup⟩ := dropFacts e lease k
  have coords := dropCoords e k q
  have back := dropReturn e.located e.link e.incoming.1
  have f := k.frame.1.platform
  have carry (u) (h : Quic.StreamDrop.RISCV64.CallFrame (dropCall a s q) u) :
      PlatformFrame a u := by
    refine ⟨fun j hj => (f.regs j hj).trans (h.keep j ?_ ?_ ?_),
      fun i hi => (f.ram i hi).trans (h.2 i hi),fun i hi => h.retains i (f.retains i hi)⟩
    · exact fun x => hj (.inl (.inl x))
    · intro eq; subst j; exact hj (.inr (by simp))
    · intro eq; subst j; exact hj (.inr (by simp))
  have ret := k.link
  rw [back] at ret
  refine ⟨?_,⟨a.calls.receive,?_⟩,?_⟩
  · refine ⟨rfl,k.pc.trans (congrArg some e.located.drop),ret,?_,e.link.release,?_,?_,?_,
      acc.codeAligned,acc.returnAligned,acc.wrapperCode,acc.calleeCode,?_,
      fun u h => (e.live u (carry u h)).2.2.2,fun u h => e.translation u (carry u h).regs,
      acc.wrapperFetch,acc.calleeFetch,?_,?_,?_,?_,?_⟩
    · intro r hit
      change (s.regs.get? r).isSome
      have sp : s.regs.get? .x2 = some (a.b.childSP .linuxRV) := k.sp
      have st : s.regs.get? .x10 = some a.b.state := k.arg
      have off : s.regs.get? .x11 = some (a.b.output+8) := k.req
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
      rcases hit with rfl|rfl|rfl <;> simp [sp,st,off]
    · rw [coords]; exact incoming
    · rw [coords]; exact acc.layout
    · rw [coords]; exact e.geometry.child_aligned
    · rw [coords]; exact acc.codeProtected
    · rw [coords]; exact acc.writeInjective
    · rw [coords]; exact acc.writeLinear
    · rw [coords]; exact acc.writesApart
    · rw [coords]; exact acc.loads
    · rw [coords]; exact acc.stores
  · refine ⟨?_,acc.rxCodeAligned,acc.rxReturnAligned,acc.rxReceiverCode,?_,
      acc.rxReceiverFetch,?_,?_,?_,?_,?_⟩
    · rw [coords]; exact acc.dispatch
    · rw [coords]; exact acc.rxProtectedCode
    · rw [coords]; exact acc.rxWriteInjective
    · rw [coords]; exact acc.rxWriteLinear
    · rw [coords]; exact acc.rxWritesApart
    · rw [coords]; exact acc.rxLoads
    · rw [coords]; exact acc.rxStores
  · rw [coords]; exact setup

end Quic.OnStopSending.RISCV64
