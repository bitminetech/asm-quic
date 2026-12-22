import Proofs.QuicOnFinARM64Child
namespace Quic.OnFin.ARM64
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


open Quic.FinishedMac (Outside)
open Quic.MessageHash.ARM64 (extractRead)

theorem writeFrame (m : Memory) (a v : Address) (fit : a.toNat+8 ≤ 2^64) :
    Outside a 8 m.read8 (m.write64 a v).read8 := by
  intro x hx
  have eq := write64_outside m a x v (fun _ hi h => hx (h.symm ▸ inside fit hi))
  simp only [Memory.read8,eq]

structure Patch (s t : State) (m : Memory) (i : Nat) : Prop where
  bytes : Restored (tls s+616) s.mem.read8 t.mem.read8 m.read8 i
  stable : Stable s m

theorem Patch.next (r : Patch s t m i) (e : Entry os base s) {v : Address}
    (addr : a = atByte (tls s+616) i) (hi : i+8 ≤ 32)
    (val : v = s.mem.read64 a) :
    Patch s t (m.write64 a v) (i+8) := by
  subst a v
  have h : (tls s+616).toNat + 32 ≤ 2^64 := e.buffers.fit
  refine ⟨r.bytes.extend h hi (by omega) ?_
    (writeFrame _ _ _ (by rw [indexNat h (by omega)];omega)),store64 r.stable.keep,?_⟩
  · intro j hj
    unfold atByte
    rw [← extractRead _ _ _ hj,word_roundtrip,extractRead _ _ _ hj]
  · intro x hx
    refine Eq.trans (write64_outside _ _ _ _ ?_) (r.stable.frame _ hx)
    intro j hj eq
    apply (e.apart hx).1
    rw [eq]
    change within (tls s+616) 32 (atByte (atByte (tls s+616) i) j)
    rw [plus]
    exact inside h (by omega)

structure Returned (base : Address) (s t : State) : Prop where
  pc : t.pc = base+72
  live : t.status = .Running
  sp : t.sp = work s
  wire : reg t 21 = reg s 0
  hash : reg t 22 = tls s+616
  stable : Stable s t.mem
  saved : ∀ j : Fin 4, reg t (BitVec.ofNat 5 (23+j.val)) = s.mem.read64 (offset (tls s+616) (8*j.val))
  result : Produced (bottom s) 1968 (pointers base s) (count s) s.mem.read8 t.mem.read8 (work s)

theorem returned (h : Launch base s t) (e : Entry os base s) {mac}
    (run : Quic.FinishedMac.ARM64.RunTo os (macPC base) delta t u mac) :
    Returned base s u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,exit,kept,same⟩ := run
  obtain ⟨sp,pc,live,_,save,out⟩ := exit
  rw [h.low,h.args,h.length e] at out
  have data : Outside (bottom s) 1968 s.mem.read8 t.mem.read8 := by rw [h.mem];exact before e
  have result := produced e.buffers e.length (by decide) (workSub e) data out
  refine ⟨pc.trans h.link,live,sp.trans h.sp,(save 2).trans h.wire,(save 3).trans h.hash,
    ⟨h.stable.keep.trans kept,?_⟩,?_,result⟩
  · intro x hx
    obtain ⟨q,y⟩ := e.apart hx
    refine Eq.trans (same x ⟨?_,?_,?_⟩) (h.stable.frame x hx)
    · rw [Quic.FinishedMac.ARM64.stackFree,h.sp,workNat e]
      rw [within,e.low] at y
      have := e.room;omega
    · change ¬within (reg t 20+616) 32 x
      rw [h.tlsPtr]
      exact q
    · change ¬within (reg t 1) 32 x
      rw [h.output,within,workNat e]
      rw [within,e.low] at y
      have := e.room;omega
  · intro j
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · exact (save 4).trans (h.saved 0)
    · exact (save 5).trans (h.saved 1)
    · exact (save 6).trans (h.saved 2)
    · exact (save 7).trans (h.saved 3)

end Quic.OnFin.ARM64
