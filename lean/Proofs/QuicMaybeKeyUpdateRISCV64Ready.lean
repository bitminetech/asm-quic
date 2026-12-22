import Proofs.QuicMaybeKeyUpdateRISCV64Jump
import Proofs.QuicMaybeKeyUpdateRISCV64Restore
import Proofs.QuicMaybeKeyUpdateFinish
import Proofs.QuicNextRxKeysRISCV64Ready

noncomputable section
namespace Quic.MaybeKeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.MaybeKeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (within atByte inside)
open Quic.KeyUpdate (writable Outside Framed Covers)
open Quic.NextRxKeys.RISCV64 (wordRead)
variable {i j k n off : Nat} {v x y : RAMMachine} {z w : Address}

theorem unchanged {scope : Nat → Prop} (h : AccessFrame s t scope) (p : Placement)
    (a : Address) (sep : ¬scope (p.physical a).toNat) :
    (view p t).byteAt a = (view p s).byteAt a :=
  congrArg (fun z : Option (BitVec 8) => z.getD 0) (h.2 _ sep)



structure Ready (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  sp : HasWord t 2 (stack s)
  owner : HasWord t 9 (conn s)
  state : HasWord t 25 (statePtr s)
  init : Native.Initialized t
  frame : AccessFrame s t (outer p s)
  slots : Slots p s t 13

theorem start (h : Pushed p base s t 13) : Ready p base s t :=
  ⟨h.sp,h.owner,h.regs 10 (by decide),h.init,h.frame,h.slots⟩

theorem Ready.outside (r : Ready p base s t) (e : Entry p base s perm) :
    Outside (bottom s) 2096 (view p s).byteAt (view p t).byteAt :=
  fun a f => unchanged r.frame p a (e.stackAlias a f)

theorem Ready.field (r : Ready p base s t) (e : Entry p base s perm) (hi : i+8 ≤ 2520) :
    mappedBytes (view p t) (offset (conn s) i) 8 =
      Quic.CrxTouches.Registered.read64 (view p s).byteAt (offset (conn s) i) := by
  rw [wordRead]
  apply Quic.InstallKeys.wordSame
  exact fun _ hj => r.outside e _ ((e.layout.part hi (by decide)).away hj)

theorem fieldAlign (e : Entry p base s perm) (hi : i < 2520) (al : i % 8 = 0) :
    (offset (conn s) i).toNat % 8 = 0 := by
  change (atByte (conn s) i).toNat % 8 = 0
  rw [e.layout.loc hi]
  have := e.layout.connAlign
  omega

theorem Ready.move (r : Ready p base s t) (mem : u.mem = t.mem) (sp : HasWord u 2 (stack s))
    (owner : HasWord u 9 (conn s)) (state : HasWord u 25 (statePtr s))
    (init : Native.Initialized u) (f : AccessFrame s u (writes p s)) : Ready p base s u := by
  refine ⟨sp,owner,state,init,⟨f.1,?_⟩,?_⟩
  · rw [mem];exact r.frame.2
  · intro j hj;unfold view;rw [mem];exact r.slots _ hj

theorem Ready.setReg (r : Ready p base s t) (ne : xreg k ≠ .x2) (ne' : xreg k ≠ .x9)
    (st : xreg k ≠ .x25) (pos : At p base s (set t z k w) off) : Ready p base s (set t z k w) :=
  r.move rfl (r.sp.keep ne.symm) (r.owner.keep ne'.symm) (r.state.keep st.symm)
    (Native.initialized_put (Native.initialized_put (Native.initialized_put r.init _ _) _ _) _ _) pos.frame

theorem Ready.jump (r : Ready p base s t) (pos : At p base s (jumped t z w) off) :
    Ready p base s (jumped t z w) :=
  r.move rfl r.sp.jump r.owner.jump r.state.jump
    (Native.initialized_put (Native.initialized_put (Native.initialized_put r.init _ _) _ _) _ _) pos.frame

theorem Ready.skip (r : Ready p base s t) (pos : At p base s (skipped t z) off) :
    Ready p base s (skipped t z) :=
  r.move rfl r.sp.skip r.owner.skip r.state.skip
    (Native.initialized_put (Native.initialized_put r.init _ _) _ _) pos.frame

theorem reg9 (h : HasWord t 9 w) : reg t .x9 = w := by
  change t.regs.get? .x9 = some w at h
  simp [reg,h]
theorem reg25 (h : HasWord t 25 w) : reg t .x25 = w := by
  change t.regs.get? .x25 = some w at h
  simp [reg,h]

end Quic.MaybeKeyUpdate.RISCV64
