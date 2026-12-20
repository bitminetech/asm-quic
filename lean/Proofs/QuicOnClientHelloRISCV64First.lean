import Proofs.QuicOnClientHelloNested
import Expected.QuicOnClientHelloRISCV64Decoder
import Proofs.QuicRd16RVBaseline
import Proofs.QuicOnClientHelloRISCV64Invoke

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Rd16 (relativeAddress)
variable {t : RAMMachine}

def wordLog (b : Buffers) : List Quic.Rd16.TraceEvent :=
  let atSite := relativeAddress (b.child .rd16)
  [(atSite 0, some (slot .linuxRV b 8,8), none),
   (atSite 2, none, none),
   (atSite 4, none, none),
   (atSite 8, some (slot .linuxRV b 0,1), none),
   (atSite 12, some (slot .linuxRV b 0+1,1), none),
   (atSite 16, none, none),
   (atSite 18, none, none),
   (atSite 20, none, some (slot .linuxRV b 16,8)),
   (atSite 22, none, none),
   (atSite 24, none, none)]

theorem decoderFar (e : Loaded l a) (k : Field) :
    44 ≤ (resume k a.b - a.b.child .rd16).toNat := by
  have cancel (x y z : Address) : x+y-(x+z) = y-z := by bv_omega
  rw [resume,← branchTarget e k]
  simp only [BitVec.add_assoc]
  rw [cancel]
  cases k <;> decide +kernel

theorem beforeReturn (e : Loaded l a) (k : Field) :
    Before (resume k a.b) (wordLog a.b) := by
  have live := before_site (decoderFar e k)
  simp only [wordLog,before_cons,before_nil,and_true]
  repeat' first | constructor | exact live _ (by decide)

theorem observedPC {base : Address} {event : Quic.Rd16.TraceEvent}
    (h : Quic.Rd16.RISCV64.observeAt base s = some event) :
    s.regs.get? .PC = some event.1 := by
  unfold Quic.Rd16.RISCV64.observeAt at h
  cases eq : s.regs.get? .PC with
  | none => simp [eq] at h
  | some pc =>
    simp only [eq,Option.bind_eq_bind,Option.bind_some] at h
    split at h <;> simp [Option.bind_eq_some_iff] at h
    all_goals first
      | (obtain ⟨_,_,rfl⟩ := h; rfl)
      | (subst event; rfl)

theorem noMore {base target : Address} {es : List Quic.Rd16.TraceEvent}
    (run : Quic.Rd16.RISCV64.Fetched base s es t) (stop : s.regs.get? .PC = some target)
    (before : Before target es) : s = t := by
  cases run with
  | done => rfl
  | next obs _ _ =>
    exact False.elim ((before_cons.mp before).1 (Option.some.inj ((observedPC obs).symm.trans stop)))

theorem firstUnique {base target : Address} {es fs : List Quic.Rd16.TraceEvent} {u : RAMMachine}
    (left : Quic.Rd16.RISCV64.Fetched base s es t) (right : Quic.Rd16.RISCV64.Fetched base s fs u)
    (before : Before target es) (before' : Before target fs)
    (done : t.regs.get? .PC = some target) (done' : u.regs.get? .PC = some target) : t = u := by
  induction left generalizing u fs with
  | done => exact noMore right done before'
  | next obs step tail ih =>
    cases right with
    | done => exact (noMore (.next obs step tail) done' before).symm
    | next _ step' tail' =>
      rw [step] at step'
      cases step'
      exact ih tail' (before_cons.mp before).2 (before_cons.mp before').2 done done'

end Quic.OnClientHello.RISCV64
