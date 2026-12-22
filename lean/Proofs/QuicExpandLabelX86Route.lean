import Proofs.QuicExpandLabelX86Select

namespace Quic.ExpandLabel.X86_64
open Quic.HkdfExtract
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.ExpandLabel.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

variable {dst : Val} {pc : Nat}

theorem externalFree (e : Entry os base s) (off : ¬ within (bottom s) 1440 a) :
    untouched s a :=
  ⟨fun hit => off (e.area.stack.sub (i:=856) (j:=8) (by decide) (by decide) _ hit),
   fun hit => off (e.area.stack.sub (i:=1360) (j:=16) (by decide) (by decide) _ hit)⟩

theorem localFree (e : Entry os base s) (hit : within (spot s k) n a)
    (lo : 864 ≤ k) (hi : k+n ≤ 1360) : untouched s a := by
  rw [within,e.area.stack.index (by omega)] at hit
  unfold untouched
  rw [within,within,e.area.stack.index (by decide),e.area.stack.index (by decide)]
  omega

theorem inbound (e : Entry os base s) (span : Span (bottom s) 1440 src n)
    (b : n ≤ 64) (lo : 864 ≤ k) (hi : k+n ≤ 1360) : Route s src (spot s k) n := by
  have inner := e.area.stack.sub (k:=1440) (i:=k) (j:=n) (by omega) (by omega)
  refine ⟨b,span.bound,e.area.stack.segment (by omega) (by omega),
    fun p hp ov => span.apart p ov (inner p hp),?_,
    fun p hp => externalFree e (span.apart _ hp),fun p hp => localFree e hp lo hi⟩
  intro p hp h
  rcases h with h|h
  · exact e.off.mp h.1 (inner p hp)
  · rw [within,e.area.stack.index (by omega),e.low] at hp
    have := e.stackLower
    omega

theorem outbound (e : Entry os base s) :
    Route s (spot s 1296) s.regs.r10 s.regs.r9.toNat := by
  have b : s.regs.r9.toNat ≤ 64 := e.buffers.length
  have h : Span (bottom s) 1440 s.regs.r10 s.regs.r9.toNat := e.buffers.output
  refine ⟨b,e.area.stack.segment (by decide) (by omega),h.bound,?_,?_,
    fun p hp => localFree e hp (by decide) (by omega),fun p hp => externalFree e (h.apart _ hp)⟩
  · exact fun p hp hit => h.apart p hp (e.area.stack.sub (i:=1296) (j:=s.regs.r9.toNat)
      (by decide) (by omega) _ hit)
  · intro p hp guarded
    rcases guarded with h'|h'
    · exact h'.2 hp
    · have off := e.off.mpr (h.apart p hp)
      have := e.stackLower
      unfold stackFree outside at off
      omega

theorem Moved.atEnd (h : Moved base s t u src (spot s k) n pc)
    (e : Entry os base s) (f : Fixed s t.mem) (hi : k+n ≤ 1360) : At base s u pc := by
  have z := h.after
  refine ⟨z.pcEq,z.live,z.df,z.sp,?_⟩
  intro a off
  rw [within,e.area.stack.index (by decide)] at off
  have sep : untouched s a := by
    unfold untouched
    rw [within,within,e.area.stack.index (by decide),e.area.stack.index (by decide)]
    omega
  rw [h.frame _ sep (by rw [within,e.area.stack.index (by omega)];omega)]
  exact f _ (by rw [within,e.area.stack.index (by decide)];exact off)

end Quic.ExpandLabel.X86_64
