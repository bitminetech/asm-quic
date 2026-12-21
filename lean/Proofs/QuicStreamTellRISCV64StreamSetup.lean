import Proofs.QuicStreamTellRISCV64StreamFrame

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subvalid submem)
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered

set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {out : Address}
    {q : Request} {i : Fin 5} {inner : Load .linuxRV}

open Quic.StreamHandle.RISCV64 (site beforeEffect finishStage beforeFinishEffect snapshot)
open Quic.StreamFree.Registered (wordAt written wordPreserved wordWritten)
open Quic.HeapAlloc (Bytes)
open Quic.TPRead.Registered (readsImage)

theorem streamResume (e : Loaded l a) (i : Fin 5) :
    Sail.BitVec.access (continuation (a.calls (streamSite .linuxRV i))) 0 = 0#1 := by
  have even : ∀ n : Fin 5, callOffset (streamSite .linuxRV n) % 2 = 0 := by decide +kernel
  rw [continuation,e.located.call e.link e.incoming.1]
  exact addEven _ _ e.aligned (even i)

theorem streamAlign (z : StreamImage a inner) (n : Nat) :
    Sail.BitVec.access (a.b.child .streamHandle + BitVec.ofNat 64 (4 * n)) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have := z.aligned
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem AtStream.setup (k : AtStream a i s out) (e : Loaded l a) (z : StreamImage a inner) :
    StreamHandle.RISCV64.SetupEntry (streamCall a i out s) (mapping a s) := by
  let c := streamCall a i out s
  have before (j : Nat) : PlatformFrame a (beforeEffect c j) :=
    (k.stageFrame e j).update .nextPC _ (by simp [platformReg,volatileReg,ScratchRegister])
  obtain ⟨_,entry,_⟩ := z.link.relocate e.located e.link i
  have align : Sail.BitVec.access (a.b.child .streamHandle - 320) 0 = 0#1 := by
    change inner.actualEntry = a.b.child .streamHandle - 320 at entry
    rw [← entry]
    apply halfword_aligned_of_toNat
    have := z.innerAligned
    omega
  refine ⟨k.pc,k.base,k.slot,k.output,k.sp,k.link,e.geometry.nested_aligned,e.geometry.childLower,
    fun j hj => z.wrapper _ _ k.frame (k.stageFrame e j) j (by omega),
    fun j _ => streamAlign z j,?_,?_,align,?_,?_,?_,?_⟩
  · exact fun j _ => (e.live _ (k.stageFrame e j)).2.2.2.2.2
  · exact fun j _ => (e.live _ (k.stageFrame e j)).2.2.2.2.1
  · exact (e.live _ (before 10)).2.2.2.2.1
  · exact e.words _ (before 1) _ (handleAccess e.geometry 24 (by decide) (by decide)).1
  · have slot : canWrite a.b (handleStack a.b) 8 := by
      simpa using (handleAccess e.geometry 0 (by decide) (by decide)).1
    exact e.words _ (before 3) _ slot
  · exact e.words _ (before 5) _ (handleAccess e.geometry 8 (by decide) (by decide)).1

end Quic.StreamTell.RISCV64
