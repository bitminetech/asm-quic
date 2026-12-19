import Proofs.QuicStateSizeRVGeometry
import Proofs.QuicStateSizeRVDecode
import Proofs.RISCV64WordRAM
import Proofs.QuicShellAddressRISCV64Effects

noncomputable section
namespace Quic.StateSize.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellSockaddr (Address TraceEvent Within Apart)
open Quic.Put24.Contract (Load)
open Quic.ShellInit.RISCV64 (executeSite Holds ReadGrant)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 2100000





variable {c : Context} {n : Load .linuxRV} {s : RAMMachine}


open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.Layout.RISCV64 (byteAt key)
open Quic.StateSize.Registered hiding stackBase Ready

theorem stackRoom (e : Entry c n) : (Region.mk (stackBase c) 160).Valid := e.geometry.stackValid

theorem admit (e : Entry c n) (h : AtLayout c n s) :
    Registered.Ready registered n c (embedded c s) := by
  let x := subContext c s
  let u := embedded c s
  have correct := keyCorrect e h
  have len : (key u.context).configExtent = 192 := by
    change (key (subContext c s)).configExtent = _
    rw [correct]; rfl
  have size : (key u.context).outputExtent = 32 := by
    change (key (subContext c s)).outputExtent = _
    rw [correct]; rfl
  refine ⟨?_,correct,?_⟩
  · have valid := stackRoom e
    have ex : u.context.extentPtr.toNat = (stackBase c).toNat+112 :=
      offset_nat valid (d := 112) (w := 16) (by change 112+16 ≤ 160; decide) (by decide)
    have ou : u.context.outputPtr.toNat = (stackBase c).toNat+128 :=
      offset_nat valid (d := 128) (w := 32) (by change 128+32 ≤ 160; decide) (by decide)
    have pv : (Region.mk c.physicalStack 160).Valid := e.physicalFrame.2
    have ph : u.context.physical.toNat = c.physicalStack.toNat+128 :=
      offset_nat pv (d := 128) (w := 32) (by change 128+32 ≤ 160; decide) (by decide)
    change (stackBase c).toNat + 160 ≤ 2^64 at valid
    change c.physicalStack.toNat + 160 ≤ 2^64 at pv
    have part (v : Address) (hit : (Region.mk u.context.outputPtr 32).Contains v) :
        ((buffers c).stack .linuxRV).Contains v := by
      change u.context.outputPtr.toNat ≤ v.toNat ∧ v.toNat < u.context.outputPtr.toNat+32 at hit
      change (stackBase c).toNat ≤ v.toNat ∧ v.toNat < (stackBase c).toNat + 160
      omega
    have st := h.ok.stable
    have aligned := e.alignedStack
    change Quic.Layout.RISCV64.Entry c.child u
    refine ⟨rfl,rfl,e.layoutAligned,h.pc,h.config,h.extents,h.layout,h.ra,h.sp,?_,
      e.alignedCode 56 (by decide),?_,e.geometry.align.1,?_,?_,?_,?_,?_,?_,e.geometry.layoutValid,
      ?_,?_,?_,e.layoutAccess,?_,?_,?_,e.platform s st,e.wordPlatform s st,?_,
      (st.1 .misa (by decide)).trans e.misa,(st.1 .senvcfg (by decide)).trans e.supervisor,
      (st.1 .menvcfg (by decide)).trans e.machine,(st.1 .cur_privilege (by decide)).trans e.privilege,
      ?_,e.mode s st,e.childAligned,e.childScope,e.layoutCode s st,?_,?_,?_,?_⟩
    · rw [(locations e).2,BitVec.add_assoc]; rfl
    · have space : 160 ≤ c.stack.toNat := e.geometry.stackRoom
      change (c.stack - 160).toNat % 16 = 0
      rw [BitVec.toNat_sub_of_le (show (160 : Address).toNat ≤ c.stack.toNat from space)]
      change (c.stack.toNat-160) % 16 = 0
      have := e.stack
      omega
    · omega
    · omega
    · rw [len]; exact e.geometry.inputValid
    · change u.context.extentPtr.toNat + 16 ≤ 2^64; omega
    · rw [size]; change u.context.outputPtr.toNat + 32 ≤ 2^64; omega
    · rw [size]; change u.context.physical.toNat + 32 ≤ 2^64; omega
    · rw [size,len]
      exact fun v hv => e.geometry.stackApart _ (by exact List.mem_cons_self) v (part v hv)
    · rw [size]
      intro v hv hit
      change u.context.outputPtr.toNat ≤ v.toNat ∧ _ at hv
      change _ ∧ v.toNat < u.context.extentPtr.toNat+16 at hit
      omega
    · rw [size]
      exact fun v hv => e.geometry.stackApart ((buffers c).child .linuxRV) (by simp) v (part v hv)
    · rw [len]; exact e.configAccess
    · intro i hi
      change c.readable (stackBase c + BitVec.ofNat 64 112 + BitVec.ofNat 64 i)
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact e.stackReadable _ (by omega)
    · rw [size]
      intro i hi
      change c.writable (stackBase c + BitVec.ofNat 64 128 + BitVec.ofNat 64 i)
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact e.stackWritable _ (by omega)
    · rw [size]; exact e.childSafe
    · obtain ⟨status,read,ok⟩ := e.mstatus
      exact ⟨status,(st.1 .mstatus (by decide)).trans read,ok⟩
    · intro i hi _
      exact e.words s st _ (Or.inr (Or.inr ⟨i,hi,rfl⟩))
    · intro i hi
      apply e.words s st
      change stackBase c + 112 + BitVec.ofNat 64 i = _ ∨ _
      rcases hi with rfl|rfl
      · left; simp
      · right; left; change stackBase c + 112 + 8#64 = _; rw [BitVec.add_assoc]; rfl
    · rw [size]
      intro i hi limit
      change OrdinaryWordWrite s (stackBase c + BitVec.ofNat 64 128 + BitVec.ofNat 64 i)
        (c.physicalStack + BitVec.ofNat 64 128 + BitVec.ofNat 64 i)
      simp only [BitVec.add_assoc,← BitVec.ofNat_add]
      apply e.save _ st _ (by omega)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      omega
    · rw [size]; exact layoutLink e h
  · change Quic.Layout.evaluate (key u.context).configExtent (key u.context).outputExtent
      (byteAt u.context u.context.configPtr) = _
    rw [len,size]
    exact publicReference _ _ (configuration e h)

end Quic.StateSize.RISCV64
