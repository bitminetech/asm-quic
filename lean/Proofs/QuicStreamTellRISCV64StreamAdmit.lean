import Proofs.QuicStreamTellRISCV64StreamAfter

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

open Quic.StreamHandle.RISCV64 (afterMemory nestedState)

theorem AtStream.finish (k : AtStream a i s out) (e : Loaded l a) (z : StreamImage a inner)
    (data : HandleData a.b (bytes a s) q) (mem : t.mem = afterMemory (streamCall a i out s) (mapping a s))
    (regs : ∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x5 → r ≠ .x6 →
      r ≠ .x7 → r ≠ .x15 → t.regs.get? r =
        (StreamHandle.RISCV64.stage (streamCall a i out s) 11).regs.get? r) :
    StreamHandle.RISCV64.FinishPlatform (streamCall a i out s) t (mapping a t) := by
  let c := streamCall a i out s
  have f := k.afterFrame e data mem regs
  have frame (j : Nat) : PlatformFrame a (finishStage c t j) := finishFrame f j
  have before (j : Nat) : PlatformFrame a (beforeFinishEffect c t j) :=
    (frame j).update .nextPC _ (by simp [platformReg,volatileReg,ScratchRegister])
  have rd := e.reads _ (before 0) _ _ (handleAccess e.geometry 24 (by decide) (by decide)).2
  obtain ⟨status,mode,reg,mprv,translation⟩ := e.translation _ (before 0).regs
  have same : mapping a (beforeFinishEffect c t 0) = mapping a t := rfl
  rw [same] at rd
  exact ⟨fun j hj => z.wrapper _ _ f (frame j) (11+j) (by omega),
    fun j _ => streamAlign z (11+j),
    fun j _ => (e.live _ (frame j)).2.2.2.2.2,fun j _ => (e.live _ (frame j)).2.2.2.2.1,
    streamResume e i,(e.live _ (before 2)).2.2.2.2.2,(e.live _ (before 2)).2.2.2.2.1,
    ⟨_,rd.1,rd.2.1⟩,rd.2.2.1,k.linkValue e data mem,⟨status,reg,mprv⟩,
    (e.live _ (before 0)).2.2.2.1,⟨mode,translation⟩⟩

theorem AtStream.establishEntry (k : AtStream a i s out) (e : Loaded l a) (z : StreamImage a inner)
    (data : HandleData a.b (bytes a s) q) :
    ∃ entry : StreamHandle.RISCV64.Entry (a.calls (streamSite .linuxRV i)) inner
      (streamCall a i out s), entry.mapping = mapping a s := by
  obtain ⟨input⟩ := e.fields
  obtain ⟨nested,shape⟩ := (k.innerReady e z data).grant e z
  obtain ⟨slide,entry,siteEq⟩ := z.link.relocate e.located e.link i
  have pc := streamEntry e i
  refine ⟨{
    mapping := mapping a s
    prologue := k.setup e z
    callState := nestedState (streamCall a i out s) (mapping a s)
    nested := nested
    nestedShape := rfl
    nestedMapping := by rw [handleSnapshot];exact shape
    suffix := ?_
    caller := ?_
    base := pc.symm
    continuation := rfl
    nestedEntry := z.link.entry
    nestedCall := z.link.site
    nestedSlide := slide
    nestedActualEntry := entry
    nestedActualCall := siteEq
    alignNested := ?_
    layout := ?_
  },rfl⟩
  · intro last mem regs
    rw [handleSnapshot]
    exact k.finish e z data mem regs
  · rw [handleSnapshot]
    exact e.located.streamMounted e.link e.incoming.1 e.geometry (k.frame.linked e)
      (exec := fun v n => ∀ j < n, a.executable (v + BitVec.ofNat 64 j))
      (fun _ _ hit j hj => e.executable _ (offset_in e.geometry.code hit hj)) i
  · exact entry ▸ z.innerAligned
  · rw [streamInput e.geometry data]
    exact input.streamLayout e.geometry k.dst _

theorem AtStream.run (k : AtStream a i s out) (e : Loaded l a) (z : StreamImage a inner)
    (data : HandleData a.b (bytes a s) q) :
    ∃ es t, StreamRun a inner i out s t es := by
  obtain ⟨entry,_⟩ := k.establishEntry e z data
  exact streamTotal entry

end Quic.StreamTell.RISCV64
