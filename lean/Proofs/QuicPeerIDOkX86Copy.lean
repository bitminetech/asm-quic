import Proofs.QuicCopyX86_64
import Proofs.QuicPeerIDOkX86Call
namespace Quic.PeerIDOk.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


variable {i j k n : Nat} {m l : Mem} {q : Bool} {v p x : Val}

structure Span (s : Cpu) (q : Bool) : Prop where
  start : (dest s q).toNat = s.regs.rsp.toNat-344+destIndex q
  lo : 56 ≤ destIndex q
  fits : destIndex q + size s ≤ 184 ∨ (192 ≤ destIndex q ∧ destIndex q + size s ≤ 234)

theorem span (e : Entry win base s) (mode : q = decide (size s ≤ 42)) : Span s q := by
  refine ⟨locNat e (by cases q <;> decide),by cases q <;> decide,?_⟩
  have := e.hostBound
  subst q
  by_cases hs : size s ≤ 42 <;> simp [destIndex,hs] <;> omega

theorem Span.localByte (h : Span s q) (e : Entry win base s)
    (hit : Quic.Copy.Inside (dest s q) (size s) p) :
    ∃ i, i < 234 ∧ ¬protect i ∧ p = loc s i := by
  have fit := h.fits
  have lo := h.lo
  have lower := e.stackLower
  unfold Quic.Copy.Inside at hit
  rw [h.start] at hit
  let k := p.toNat-(s.regs.rsp.toNat-344)
  have hk : k < 234 := by unfold k;omega
  refine ⟨k,hk,by unfold protect k;omega,?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [locNat e (by omega)]
  unfold k;omega

theorem Span.hit (h : Span s q) (e : Entry win base s)
    (inside : Quic.Copy.Inside (dest s q) (size s) p) : ¬stackFree s p := by
  obtain ⟨i,hi,_,rfl⟩ := h.localByte e inside
  have lo := e.stackLower
  unfold stackFree outside
  rw [locNat e (by omega)];omega

theorem copyArgs (e : Entry win base s) (h : CopyStart base s t q) :
    ∃ entry : Quic.Copy.X86_64.Entry (copyPC base) t, entry.count = size s := by
  have range := span e h.mode
  have lo := e.stackLower
  have align := e.stackAlign
  have fits := range.fits
  have bound := e.hostBound
  have hostEnd := e.tlsEnd
  refine ⟨⟨h.pc,h.live,h.df,?_,size s,?_,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · intro i hi
    exact (h.packed.stable.away e (e.copySeparate i hi).1).trans (e.copyLoaded i hi)
  · rw [h.arg,h.amount]
  · rw [h.src,hostNat e];omega
  · rw [h.dst,range.start];omega
  · rw [h.dst,h.src]
    intro p hit hostHit
    apply range.hit e hit
    apply (e.separate _ _).1
    unfold Quic.Copy.Inside at hostHit
    rw [hostNat e] at hostHit
    unfold Native.inside
    omega
  · rw [h.dst]
    intro p hit i hi same
    exact range.hit e hit (same.symm ▸ (e.copySeparate i hi).1)
  · rw [h.dst,h.sp]
    intro p hit i hi same
    subst p
    unfold Quic.Copy.Inside Quic.Copy.address at hit
    rw [range.start,slotByte e (by decide) hi] at hit
    omega
  · rw [h.dst,h.arg]
    intro p hit i hi same
    subst p
    unfold Quic.Copy.Inside Quic.Copy.address at hit
    rw [range.start,locAdd,locNat e (by omega)] at hit
    omega
  · rw [h.sp,slotNat e (by decide)];omega
  · rw [h.dst,h.src,h.arg,locNat e (by decide)]
    exact ⟨destAlign e q,hostAlign e,by omega⟩
  · rw [h.sp,h.ret];exact e.codeValid _ (by cases q <;> decide)

structure Copied (base : Val) (s t : Cpu) (q : Bool) : Prop where
  pc : t.rip = offset base (resume q)
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = s.regs.rsp-344
  bp : t.regs.rbp = tls s
  count : t.regs.r12 = BitVec.ofNat 64 (size s)
  mode : q = decide (size s ≤ 42)
  packed : Packed s t.mem q
  bytes : collect t.mem.read (dest s q) (size s) = collect s.mem.read (host s) (size s)

def copyLog (base : Val) (s : Cpu) (q : Bool) :=
  Quic.Copy.X86_64.expectedTrace (copyPC base) (dest s q) (host s) (loc s 240)
    (spillAddress s 44) (size s)

theorem copied (e : Entry win base s) (h : CopyStart base s t q) :
    ∃ u, Quic.Copy.X86_64.Executes (copyPC base) (copyLog base s q) t u ∧ Copied base s u q := by
  obtain ⟨entry,k⟩ := copyArgs e h
  obtain ⟨u,run,pc,live,regs,same,copy⟩ := Quic.Copy.X86_64.call _ _ entry
  rw [h.dst,h.src,h.arg,h.sp,k] at run
  rw [h.sp,h.ret] at pc
  rw [h.dst,h.src,k] at copy
  have range := span e h.mode
  have lo := e.stackLower
  have fits := range.fits
  refine ⟨u,run,pc,live,(congrArg (fun a => a.1.df) same).trans h.df,?_,?_,?_,h.mode,
    ⟨?_,h.packed.header.keep ?_⟩,?_⟩
  · rw [regs]
    change t.regs.rsp+8 = _
    rw [h.sp,spillAddress,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  · rw [regs];exact h.bp
  · rw [regs];exact h.count
  · intro p hp
    rw [copy p,if_neg,h.packed.stable p hp]
    intro hit
    obtain ⟨i,hi,_,rfl⟩ := range.localByte e hit
    exact locBusy e (by omega) hp
  · intro i hi
    refine (copy _).trans (if_neg ?_)
    intro hit
    obtain ⟨j,hj,ne,eq⟩ := range.localByte e hit
    unfold protect at hi ne
    exact locSep e (by omega) (by omega) (by omega) eq
  · apply collect_same
    intro i hi
    have atDest : (offset (dest s q) i).toNat = (dest s q).toNat+i := by
      have := range.start
      exact offset_nat _ _ (by omega)
    have hit : Quic.Copy.Inside (dest s q) (size s) (offset (dest s q) i) := by
      unfold Quic.Copy.Inside;omega
    rw [copy _,if_pos hit,atDest,Nat.add_sub_cancel_left]
    change t.mem.read (offset (offset (tls s) 320) i) = s.mem.read (offset (offset (tls s) 320) i)
    rw [plus]; exact h.packed.stable.tlsByte e (by have := e.hostBound;omega)

end Quic.PeerIDOk.X86_64
