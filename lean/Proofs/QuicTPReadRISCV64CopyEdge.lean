import Proofs.QuicTPReadRISCV64TokenExit
import Expected.QuicTPReadRISCV64Copy
import Proofs.QuicTPReadCopyRoute
import Proofs.QuicCopyRISCV64Baseline

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}


def tokenSite : Site .linuxRV := ⟨4,by decide⟩
def tokenOffset : Nat := 652
def tokenDistance : BitVec 21 := -22236

theorem copyPresent : used .linuxRV .copy := by
  unfold used
  decide +kernel

theorem copyTarget (e : Loaded l a) :
    a.b.entry + BitVec.ofNat 64 tokenOffset + sign_extend (m := 64) tokenDistance =
      a.b.child .copy := by
  have delta : (callSite tokenSite).entry - (linkMap .linuxRV).entry =
      BitVec.ofNat 64 tokenOffset + sign_extend (m := 64) tokenDistance := by rfl
  have child := e.located.child tokenSite
  rw [show (callSite tokenSite).kind = .copy by rfl] at child
  rw [child,(a.calls tokenSite).entryIdentity,(e.link _).1,(e.link _).2.2,
    e.located.entry,l.entryIdentity,e.incoming.1]
  have slide (x y shift off : Address) (eq : y - x = off) :
      x + shift + off = y + shift := by
    rw [← eq,BitVec.add_assoc,BitVec.add_comm shift,← BitVec.add_assoc,
      BitVec.add_comm x,BitVec.sub_add_cancel]
  rw [BitVec.add_assoc]
  exact slide _ _ _ _ delta

def copyResume (b : Buffers) := b.entry + BitVec.ofNat 64 (tokenOffset + 4)

theorem copyResumeAddress (e : Loaded l a) :
    continuation (a.calls tokenSite) = copyResume a.b := by
  have off : (callSite tokenSite).edge.site + BitVec.ofNat 64 (.linuxRV : Profile).callLength =
      (linkMap .linuxRV).entry + BitVec.ofNat 64 (tokenOffset + 4) := by rfl
  have swap (x s d : Address) : x+s+d = x+d+s := by
    rw [BitVec.add_assoc,BitVec.add_comm s,← BitVec.add_assoc]
  rw [continuation,(a.calls tokenSite).callIdentity,(e.link _).2.1,(e.link _).2.2,
    copyResume,e.located.entry,l.entryIdentity,e.incoming.1,swap,off,swap]

private theorem copyReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

theorem copyOp (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt tokenOffset).run s = .ok (.JAL (tokenDistance,r 1)) s := by
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled, hartSupports, run_pure]
  change (encdec_backwards 0x925fa0ef).run s = _
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,copyReg,enabled,↓reduceIte]
  all_goals rfl

def callToken (a : Invocation) (s : RAMMachine) :=
  callStep a.b.entry tokenOffset (a.b.child .copy) s

theorem copyStep (e : Loaded l a) (pc : At (a := a) l s tokenOffset) :
    let t := callToken a s
    Runs a [observe (address a.b.entry tokenOffset) tokenOffset s] s t ∧
      t.regs.get? .PC = some (a.b.child .copy) ∧ CallFrame a t ∧
      t.regs.get? .x1 = some (copyResume a.b) := by
  have child := e.located.child tokenSite
  rw [show (callSite tokenSite).kind = .copy by rfl] at child
  have aligned : (a.b.child .copy).toNat % 4 = 0 := by
    rw [child,(a.calls _).entryIdentity,(e.link _).1,(e.link _).2.2,l.elfFixed (by simp)]
    decide +kernel
  have ran := one_call e pc (by decide +kernel) (by rfl)
    (copyOp s (e.controls _ pc.frame).2.2) tokenDistance rfl _ (copyTarget e) aligned
  rw [← e.located.entry] at ran
  exact ran

end Quic.TPRead.RISCV64
