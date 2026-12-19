import Proofs.QuicTPReadRISCV64CopyRun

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


open Quic.Copy.RISCV64 (EntryInput EntryReady LoopGrants DestinationPlacement)

def copyCall (a : Invocation) := a.calls tokenSite

def copyInput (a : Invocation) (s : RAMMachine) (cur : Address) : Quic.Copy.RISCV64.Input :=
  ⟨⟨a.b.child .copy,tokenBase .linuxRV a.b,cur,cell .linuxRV a.b 160,s⟩,
   mapping a s,a.physical,a.b.stackBase .linuxRV⟩

theorem copyBinding (e : Loaded l a) :
    (copyCall a).actualEntry = a.b.child .copy ∧
    Quic.Copy.Registered.continuation (copyCall a) = copyResume a.b ∧
    Sail.BitVec.access (Quic.Copy.Registered.continuation (copyCall a)) 0 = 0#1 := by
  have pos := e.located.child tokenSite
  rw [show (callSite tokenSite).kind = .copy from rfl] at pos
  refine ⟨pos.symm,copyResumeAddress e,?_⟩
  have link := (e.link tokenSite).2.1
  rw [Quic.Copy.Registered.continuation,copyCall,(a.calls tokenSite).callIdentity,link,
    (a.calls tokenSite).elfFixed (by simp)]
  decide +kernel

theorem copyByte (e : Loaded l a) (hi : i < 16) :
    let x := relativeAddress (tokenBase .linuxRV a.b) i
    (∀ y, a.physical x = a.physical y → x = y) ∧ ¬ a.footprint (a.physical x).toNat := by
  let x := relativeAddress (tokenBase .linuxRV a.b) i
  have ok : canWrite a.b x 1 :=
    ⟨.inl rfl,Nat.mod_one _,.inr (e.geometry.tokenByte hi).2.1⟩
  have inj := fun y => e.writeInjective x y 1 ok 0 (by decide)
  have sep := e.writesApart x 1 ok 0 (by decide)
  simpa using And.intro inj sep

theorem CopyArrived.size (h : CopyArrived a s cur last wire q) (e : Loaded l a) :
    ((copyInput a s cur).call.remaining (mapping a s)).toNat = 16 := by
  have eq := (mappedWord (a := a) (s := s) (e.geometry.frameFit (d := 160) (by decide)) rfl).trans h.count
  change (mappedBytes (mapping a s) (cell .linuxRV a.b 160) 8).toNat = 16
  rw [eq];rfl

theorem CopyArrived.keyEq (h : CopyArrived a s cur last wire q) (e : Loaded l a) :
    Quic.Copy.RISCV64.key (copyCall a) (copyInput a s cur) =
      copyKey .linuxRV a.b cur (copyResume a.b) := by
  have n := h.size e
  rw [Quic.Copy.RISCV64.key,(copyBinding e).2.1]
  exact congrArg (fun count => Quic.Copy.Registered.Public.mk (a.b.child .copy)
    (tokenBase .linuxRV a.b) cur (cell .linuxRV a.b 160) (a.b.stackBase .linuxRV)
    (copyResume a.b) count) n

/-- Platform access to the copy image and to the memory used by its two phases.
    These are the same grants as the registered copy's input contract. -/
structure CopyGrant (a : Invocation) : Prop where
  code : CopyCode .linuxRV a.b (copyResume a.b)
  access : ∀ s cur last wire q, CopyArrived a s cur last wire q →
    tokenMask .linuxRV a.b cur = 0 →
    inside a.b.input cur 16 →
    let p := (copyInput a s cur).call
    let map := mapping a s
    EntryReady p map ∧ LoopGrants map a.physical (p.start map a.physical) p.eight (copyResume a.b) ∧
      DestinationPlacement p map a.physical

theorem CopyArrived.certify (h : CopyArrived a s cur last wire q) (e : Loaded l a)
    (z : CopyGrant a) (seg : Segment a.b m cur last v) (sz : v.length = 16)
    (aligned : tokenMask .linuxRV a.b cur = 0) :
    Quic.Copy.RISCV64.Loaded (copyCall a) (copyInput a s cur) := by
  have g := e.geometry
  have area := g.copyArea z.code seg sz aligned
  obtain ⟨placed,ret,even⟩ := copyBinding e
  have src := seg.inside_input
  rw [sz] at src
  obtain ⟨ready,loan,place⟩ := z.access _ _ _ _ _ h aligned src
  have n := h.size e
  refine ⟨placed.symm,by rw [h.keyEq e];exact area,ready,h.sp,g.child_aligned,even,?_,
    place,fun _ _ => rfl,?_⟩
  · rw [ret];exact loan
  · intro x miss i hi eq
    change i < ((copyInput a s cur).call.remaining (mapping a s)).toNat at hi
    rw [n] at hi
    have same := (copyByte e hi).1 x (BitVec.eq_of_toNat_eq eq.symm)
    apply miss
    change Quic.Copy.Inside (tokenBase .linuxRV a.b)
      ((copyInput a s cur).call.remaining (mapping a s)).toNat x
    rw [n,← same];exact (g.tokenByte hi).1

end Quic.TPRead.RISCV64
