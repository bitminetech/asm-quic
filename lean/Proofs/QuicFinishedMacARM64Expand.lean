import Proofs.QuicFinishedMacARM64Setup
import Expected.QuicFinishedMacARM64Supply
import Proofs.QuicDeriveSecretARM64Bridge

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

theorem Launch.low (h : Launch base s t) : Quic.ExpandLabel.ARM64.bottom t = bottom s := by
  rw [Quic.ExpandLabel.ARM64.bottom,h.sp,work,BitVec.sub_sub];rfl

theorem Launch.visible {x y : State} (h : Launch base s t) (g : Launch base x y) (p : Public s x) :
    Quic.ExpandLabel.ARM64.Public t y := by
  unfold Quic.ExpandLabel.ARM64.Public
  rw [h.sp,g.sp,h.args,g.args]
  refine ⟨?_,?_,h.link.trans g.link.symm⟩
  · rw [work,work,p.1]
  · simp only [expandArgs,pointers,bottom,p.1,p.2.1]

theorem narrow {x : Address} (h : Quic.ExpandLabel.Span (bottom s) 1792 x n) :
    Quic.ExpandLabel.Span (bottom s) 1408 x n :=
  ⟨h.bound,fun p hit bad => h.apart p hit ⟨bad.1,by have := bad.2; omega⟩⟩

theorem Entry.workNat (e : Entry os base s) : (work s).toNat = s.sp.toNat-384 :=
  minusNat _ 384 (by have := e.room;omega)

theorem Launch.entry (h : Launch base s t) (e : Entry os base s) (r : Supply os base delta s) :
    Quic.ExpandLabel.ARM64.Entry os (expandPC base) t := by
  have keep := h.fixed.stable.keep
  have g := r.loaded t.mem keep.perm (fun a w _ => h.fixed.unchanged a w)
  have read {a : Address} {n : Nat} (grant : Readable s.mem a n) : Readable t.mem a n :=
    fun i k fit => keep.readable _ _ (grant i k fit)
  have secret : Quic.ExpandLabel.ARM64.reg t 0 = reg s 0 := congrArg Quic.ExpandLabel.Args.secret h.args
  have label : Quic.ExpandLabel.ARM64.reg t 1 = base+18087 := congrArg Quic.ExpandLabel.Args.label h.args
  have size : Quic.ExpandLabel.ARM64.reg t 2 = 8 := congrArg Quic.ExpandLabel.Args.labelLen h.args
  have cnt : Quic.ExpandLabel.ARM64.reg t 4 = 0 := congrArg Quic.ExpandLabel.Args.contextLen h.args
  have len : Quic.ExpandLabel.ARM64.reg t 5 = 32 := congrArg Quic.ExpandLabel.Args.length h.args
  have addr : Quic.ExpandLabel.ARM64.reg t 6 = spot s 1432 := congrArg Quic.ExpandLabel.Args.dst h.args
  have lo : t.sp-1408 = bottom s := h.low
  have clear {p} (f : free s p) : Quic.ExpandLabel.ARM64.free t p := by
    refine ⟨?_,?_⟩
    · rw [Quic.ExpandLabel.ARM64.stackFree,h.sp,e.workNat]
      have sep := f.1
      unfold stackFree at sep
      omega
    · rw [addr,len]
      exact fun hit => e.off.mp f.1 (e.buffers.stackKey p hit)
  refine ⟨h.pc,h.live,workAlign e h.sp,?_,?_,?_,?_,?_,?_,g.codeEnd,g.code,
    fun i hi => clear (g.codeFree i hi),g.copyExtent,g.copyLoaded,fun i hi => clear (g.copyFree i hi),
    ?_,?_,g.shaExtent,g.shaLoaded,fun a ha => clear (g.shaFree a ha),?_⟩
  · rw [h.sp,e.workNat];have := e.room;omega
  · rw [h.low,h.args]
    refine ⟨show 8 ≤ 32 by decide,show 0 ≤ 32 by decide,show 32 ≤ 64 by decide,
      narrow e.buffers.secret,narrow e.buffers.literal,⟨show 0+0 ≤ 2^64 by decide,?_⟩,
      ⟨e.stack.segment (i:=1432) (j:=32) (by decide) (by decide),?_⟩⟩
    · intro a bad
      change within 0 0 a at bad
      unfold within at bad;omega
    · intro a hit
      change within (spot s 1432) 32 a at hit
      rw [within,spot,e.stack.index (by decide)] at hit
      unfold within;omega
  · rw [secret];exact read r.secretRead
  · rw [label,size];exact read r.labelRead
  · rw [cnt]
    intro i k fit
    change i+k ≤ 0 at fit
    rw [show k = 0 by omega]
    rfl
  · rw [addr,len]
    intro a hit
    have sub := e.buffers.stackKey a hit
    unfold within at sub
    let j := a.toNat - (bottom s).toNat
    have bound : j < 1792 := by unfold j;omega
    have eq : spot s j = a := by
      apply BitVec.eq_of_toNat_eq
      rw [spot,e.stack.index bound]
      unfold j;omega
    rw [← eq]
    exact h.fixed.permit e (by omega)
  · rw [lo]
    exact fun i k fit => h.fixed.read e (i:=i) (k:=k) (by omega)
  · rw [lo]
    exact fun i k fit => h.fixed.permit e (i:=i) (k:=k) (by omega)
  · intro body hb
    obtain ⟨fit,loaded,sep⟩ := g.crypto body hb
    exact ⟨fit,loaded,fun i hi => clear (sep i hi)⟩

end Quic.FinishedMac.ARM64
