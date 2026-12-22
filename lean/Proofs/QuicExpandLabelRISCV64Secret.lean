import Proofs.QuicExpandLabelRISCV64Init
noncomputable section
namespace Quic.ExpandLabel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.ExpandLabel.Registered
open Quic.HkdfExtract (within atByte Stack Delta inside)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {tag next v x y src : Address}


open Quic.HkdfExtract (Header)

structure Secret (p : Placement) (s t : RAMMachine) : Prop where
  header : Header (rd p t) (offset (stack s) 112)
  data : collect (view p t).byteAt (offset (stack s) 136) 32 =
    collect (view p s).byteAt (pointers s).secret 32

theorem Secret.keep (h : Secret p s t) (e : Entry p base s perm) (d : Same p s t u 112 56) :
    Secret p s u := by
  refine ⟨h.header.keep ?_,(d.bytes e (by decide) (by decide) (by decide)).trans h.data⟩
  intro i hi
  change rd p u (offset (offset (stack s) 112) (8 * i)) = rd p t (offset (offset (stack s) 112) (8 * i))
  rw [offsetPlus]
  exact d.word e (by omega) (by omega) (by decide)

def secretLog (base : Address) (s : RAMMachine) :=
  initLog base s ++ copyLog base (stack s) (stack s) (pointers s).secret 68 136 32

theorem stageSecret (e : Entry p base s perm) :
    ∃ u, Path base s (secretLog base s) u ∧ At p base s u 146 ∧
      Held (snapshot s 9) p s u ∧ Local p s u ∧ Secret p s u := by
  obtain ⟨t,q,a,f,h⟩ := initHeader e
  have g := inbound (off:=136) e e.buffers.secret (fun _ _ h => .inr (.inl h))
    (by decide) (by decide) (by decide)
  obtain ⟨u,r,m⟩ := copy e (.inl rfl) g a
  have same : Same p s t u 112 24 := m.same e (by decide) (by decide)
  refine ⟨u,q.trans r,m.pos,m.held,m.localMem e (by decide) f,h.keep ?_,m.data e f e.buffers.secret⟩
  intro i hi
  change rd p u (offset (offset (stack s) 112) (8 * i)) = rd p t (offset (offset (stack s) 112) (8 * i))
  rw [offsetPlus]
  exact same.word e (by omega) (by omega) (by decide)

theorem At.srli (h : At p base s t 150) (e : Entry p base s perm) (read : HasWord t 22 v) :
    let u := set t (offset base 154) 5 (v >>> 8)
    Path base t [quiet base 150] u ∧ At p base s u 154 := by
  refine h.setReg e site150 5 (v >>> 8) ?_
  let m := stage t (offset base 154)
  have a : (rX_bits (r 22)).run m = .ok v m :=
    stage_reads _ 22 v (.inr (valid 22 (by decide))) read
  change (execute_SHIFTIOP 8 (r 22) (r 5) .SRLI).run m = _
  simp only [execute_SHIFTIOP,run_bind,a,run_pure]
  rfl

abbrev infoPtr (s : RAMMachine) := offset (stack s) 192

theorem setInfo (e : Entry p base s perm) (pos : At p base s t 146) (h : Held tag p s t) :
    let u := set t (offset base 150) 24 (infoPtr s)
    Path base t [quiet base 146] u ∧ At p base s u 150 ∧ Held (infoPtr s) p s u := by
  obtain ⟨q,a⟩ := pos.addi e h.sp (.inr (valid 2 (by decide))) 24 (valid 24 (by decide)) 192 site146
  exact ⟨q,a,h.sp.keep (by decide),
    h.secret.keep (by decide),
    h.label.keep (by decide),
    h.labelLen.keep (by decide),
    h.context.keep (by decide),
    h.contextLen.keep (by decide),
    h.length.keep (by decide),
    h.dst.keep (by decide),
    written a (by decide),initializedSet h.init,h.slots⟩

end Quic.ExpandLabel.RISCV64
