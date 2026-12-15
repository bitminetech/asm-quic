import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Scale

namespace Quic.HistoryReserve.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

theorem spillLocal (s : Cpu) (x : Val) (c : Call os) {j : Nat} (hi : j ≤ 16) :
    localWord c (spill c s (8+32) x) j = localWord c s j := by
  have ap : argumentOffset os.profile = 40 := by cases os <;> rfl
  have f := argumentSlot os.profile
  rw [ap] at f
  have top : 8+j+8 ≤ stackLimit os.profile := by
    rw [show stackLimit os.profile = 136 by cases os <;> rfl];omega
  have fit : (slot c.d.b os.profile (8+j)).toNat + 8 ≤ 2^64 :=
    Nat.le_trans (slotWithin c.d top).2 c.d.valid.frame
  have adj : Offset (fp c.d.b) j = slot c.d.b os.profile (8+j) := by
    unfold slot;rw [stackFrame];simp only [fp,stack,Offset,BitVec.ofNat_add];bv_omega
  have apart : Separate (8+32) (8+j) := by right;omega
  unfold localWord
  rw [adj,read8View _ _ fit,read8View _ _ fit,spillView c s f,
    putApart (slotSeparate c.d (by have := f.stack;omega) (by omega) apart)]

theorem allocateBlock (small : c.d.a.requestSlots ≤ c.d.a.heap.bytes)
    (h : Invariant c .allocate c.d.a.readByte s) :
    Reaches c s .allocate .allocated ((response c.d.a).after c.d.a.readByte) := by
  obtain ⟨ready,pc,state,_,trailer,old,_,count,src,n⟩ := h
  have hs : At c c.d.a.readByte 250 s := ⟨ready,pc⟩
  let x := BitVec.ofNat 64 (requestBytes c.d.a)
  have sz : argumentOffset os.profile = 8+32 := by cases os <;> rfl
  have f := argumentSlot os.profile
  rw [sz] at f
  obtain ⟨p₀,h₀,regs,mem⟩ := scaleRequest hs n small
  obtain ⟨p₁,h₁⟩ := spillAt .rdi 32 h₀ 65 (by decide) rfl rfl f (x := x)
    (by rw [regs];rfl)
  obtain ⟨p₂,h₂⟩ := moveAt .rdi .r15 h₁ 66 (by decide) rfl rfl (x := c.d.b.state)
    (by change (scaled s).regs.r15 = _;rw [regs];exact state) rfl
  obtain ⟨p₃,h₃⟩ := addressAt .rsi 32 h₂ 67 (by decide) rfl rfl rfl
  obtain ⟨p₄,h₄⟩ := addressAt .rdx 40 h₃ 68 (by decide) rfl rfl rfl
  have arg : Offset (fp c.d.b) 32 = c.d.allocBuffers.requested := by
    change _ = slot c.d.b os.profile (argumentOffset os.profile)
    unfold slot;rw [stackFrame,sz];simp only [Offset,fp,stack];bv_omega
  have ans : Offset (fp c.d.b) 40 = c.d.allocBuffers.payload := by
    change _ = slot c.d.b os.profile (argumentOffset os.profile+8)
    unfold slot;rw [stackFrame,sz];simp only [Offset,fp,stack];bv_omega
  have req : HeapAlloc.Registered.requestWord (bytes (spill c (scaled s) (8+32) x).mem) c.d.allocBuffers =
      requestBytes c.d.a := by
    unfold HeapAlloc.Registered.requestWord Data.allocBuffers
    dsimp only
    rw [sz,spillRead c (scaled s) f];exact scaledFits _ small
  have locals (j : Nat) (hj : j ≤ 16) :
      localWord c (spill c (scaled s) (8+32) x) j = localWord c s j := by
    rw [spillLocal _ _ _ hj];unfold localWord;rw [mem]
  obtain ⟨t,ht,tail,bound⟩ := allocTail h₄ rfl arg ans
    (by change (scaled s).regs.r15 = _;rw [regs];exact state)
    (by change (scaled s).regs.r12 = _;rw [regs];exact trailer)
    (by change (scaled s).regs.r13 = _;rw [regs];exact old)
    ((locals 8 (by decide)).trans count) ((locals 16 (by decide)).trans src) req
  exact finishBlock ht (p₀.cons (p₁.cons (p₂.cons (p₃.cons (p₄.cons tail))))) bound


end Quic.HistoryReserve.X86_64
