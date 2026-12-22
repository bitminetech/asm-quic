import Proofs.QuicFinishedMacARM64Expand

namespace Quic.FinishedMac.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta Header inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


variable {delta : Address}

theorem Headers.frame (h : Headers s m)
    (same : ∀ i, 1408 ≤ i → i < 1488 → (i < 1432 ∨ 1464 ≤ i) →
      l.cells (spot s i) = m.cells (spot s i)) : Headers s l := by
  have word (k : Nat) (hk : k = 1408 ∨ k = 1464) (hd : Header m.read64 (spot s k)) :
      Header l.read64 (spot s k) := by
    apply hd.keep
    intro q hq
    apply read64_agrees
    intro j hj
    change l.cells (atByte (atByte (spot s k) (8*q)) j) = m.cells (atByte (atByte (spot s k) (8*q)) j)
    unfold spot
    rw [plus,plus]
    exact same _ (by omega) (by omega) (by omega)
  exact ⟨word _ (.inl rfl) h.salt,word _ (.inr rfl) h.ikm⟩

structure Derived (base : Address) (s t : State) : Prop where
  pc : t.pc = base+140
  live : t.status = .Running
  sp : t.sp = work s
  tlsPtr : reg t 20 = tls s
  dst : reg t 22 = reg s 1
  fixed : Local s t.mem
  headers : Headers s t.mem
  result : Expanded (bottom s) 1792 (pointers base s) (count s) s.mem.read8 t.mem.read8

theorem Launch.done (h : Launch base s t) (e : Entry os base s) (g : Supply os base delta s) {log}
    (run : Quic.ExpandLabel.ARM64.Returned os (expandPC base) t log u) :
    Derived base s u := by
  have entry := h.entry e g
  obtain ⟨⟨_,_,_,_,_,⟨sp,pc,live,_,nv,post⟩,_⟩,stable⟩ := run
  rw [h.low,h.args] at post
  have room := e.room
  have low := e.low
  have same (a : Address) (off : ¬within (bottom s) 1408 a) (dst : ¬within (spot s 1432) 32 a) :
      u.mem.cells a = t.mem.cells a := by
    apply stable.clearRead entry
    refine ⟨?_,?_⟩
    · rw [Quic.ExpandLabel.ARM64.stackFree,h.sp,e.workNat]
      unfold within at off
      omega
    · have addr : Quic.ExpandLabel.ARM64.reg t 6 = spot s 1432 := congrArg Quic.ExpandLabel.Args.dst h.args
      have len : Quic.ExpandLabel.ARM64.reg t 5 = 32 := congrArg Quic.ExpandLabel.Args.length h.args
      rw [addr,len];exact dst
  have fixed : Local s u.mem := by
    have outside (a) (w : stackFree s a) : u.mem.cells a = t.mem.cells a :=
      same a (fun hit => e.off.mp w ⟨hit.1,by have := hit.2;omega⟩)
        (fun hit => e.off.mp w (e.buffers.stackKey a hit))
    refine ⟨⟨h.fixed.stable.keep.trans stable.keep,?_⟩,fun a w =>
      (outside a w).trans (h.fixed.unchanged a w)⟩
    intro a ha
    apply Eq.trans _ (h.fixed.stable.frame _ ha)
    rcases ha with f|w
    · exact outside _ f.1
    · apply same
      · unfold within;omega
      · rw [within,spot,e.stack.index (by decide)];omega
  have before : Outside (bottom s) 1792 s.mem.read8 t.mem.read8 := by
    intro a away
    simp only [Memory.read8,h.fixed.unchanged a (e.off.mpr away)]
  refine ⟨pc.trans h.link,live,sp.trans h.sp,(nv 1).trans h.tlsPtr,(nv 3).trans h.dst,fixed,
    h.headers.frame ?_,expanded e.buffers e.literal before (by decide) post (count s)⟩
  · intro k lo hi gap
    apply same
    · rw [within,spot,e.stack.index (by omega)];omega
    · unfold spot
      rw [within,e.stack.index (by decide),e.stack.index (by omega)];omega

end Quic.FinishedMac.ARM64
