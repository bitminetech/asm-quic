import Proofs.QuicTPReadX86CommitSites

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}



open Quic.StreamFree.Registered (submem subinside written)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.TPWrite.X86_64 (repeatStep emptyStep moveByte byteWrite)

structure CommitAt (a : Invocation os) (s : Cpu) (off : Nat) : Prop where
  frame : Framed a s
  live : s.ms = none
  pc : s.rip = a.b.entry + BitVec.ofNat 64 off
  sp : s.regs.rsp = a.b.fp os.profile
  conn : s.regs.rbx = a.b.connection
  df : s.flags.df = false
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  bank : Saved os.profile a.b (bytes s.mem) (saved a.initial)

theorem CommitAt.bankKeep (h : CommitAt a s i) (e : Loaded l a)
    (keep : ∀ v : Address, (a.b.scratch os.profile).Contains v → m v.toNat = bytes s.mem v.toNat) :
    Saved os.profile a.b m (saved a.initial) := by
  apply h.bank.keep _ e.geometry keep
  intro d v mem
  have eq := List.mem_map_of_mem (f := Prod.fst) mem
  simp [saved] at eq
  rw [show Quic.TPRead.Registered.frame os.profile = 248 by cases os <;> rfl]
  omega

structure Transfer (p : Profile) (b : Buffers) (off src dst n : Nat) : Prop where
  site : off = 1380 ∨ off = 1404
  source : src+n ≤ Quic.TPRead.Registered.frame p
  dest : dst+n ≤ extent

structure CopiedPrefix (p : Profile) (b : Buffers) (m t : Bytes) (src dst n : Nat) : Prop where
  kept : ∀ x : Address, (b.scratch p).Contains x → t x.toNat = m x.toNat
  same : ∀ i, ¬ (dst ≤ i ∧ i < dst+n) → view t b.connection i = view m b.connection i
  copied : ∀ i < n, view t b.connection (dst+i) = m ((cell p b src).toNat+i)

theorem CopiedPrefix.start (p : Profile) (b : Buffers) (m : Bytes) (src dst : Nat) :
    CopiedPrefix p b m m src dst 0 := ⟨fun _ _ => rfl,fun _ _ => rfl,by simp⟩

variable {off src dst count : Nat}

structure Moving (a : Invocation os) (s : Cpu) (m : Bytes) (off src dst count i : Nat) : Prop where
  entry : CommitAt a s off
  fromPtr : s.regs.rsi = relativeAddress (cell os.profile a.b src) i
  toPtr : s.regs.rdi = relativeAddress (fieldAddr a.b dst) i
  remaining : s.regs.rcx = BitVec.ofNat 64 (count-i)
  buffer : CopiedPrefix os.profile a.b m (bytes s.mem) src dst i

def outputByteLog (p : Profile) (b : Buffers) (off src dst i : Nat) : List Event :=
  [⟨b.entry+BitVec.ofNat 64 off,2,[(.read,relativeAddress (cell p b src) i,1),
    (.write,relativeAddress (fieldAddr b dst) i,1)]⟩]

theorem Transfer.access (h : Transfer os.profile a.b off src dst count) (e : Loaded l a)
    (hi : i < count) :
    let x := relativeAddress (cell os.profile a.b src) i
    let y := relativeAddress (fieldAddr a.b dst) i
    (a.b.scratch os.profile).Contains x ∧
    x.toNat = (cell os.profile a.b src).toNat+i ∧ a.b.record.Contains y ∧
    y.toNat = a.b.connection.toNat + (dst+i) ∧
    Scoped os.profile a.b (outputByteLog os.profile a.b off src dst i) := by
  have g := e.geometry
  have rs := g.frameWord h.source (by omega)
  have rd := inside_offset g.record (d := dst) h.dest (by omega)
  have ss := subvalid g.scratch rs
  have sd := subvalid g.record rd
  have pos : (relativeAddress (fieldAddr a.b dst) i).toNat = (fieldAddr a.b dst).toNat+i :=
    offset_nat sd (d := i) (w := 1) hi (by decide)
  have d := h.dest
  rw [fieldPosition g (by omega : dst < extent),Nat.add_assoc] at pos
  refine ⟨offset_in g.scratch rs hi,offset_nat ss (w := 1) hi (by decide),offset_in g.record rd hi,pos,?_⟩
  refine Scoped.cons (g.observed (d := off)
    (by rw [size os];rcases h.site with rfl|rfl <;> decide) (by decide) ?_) .empty
  intro x mem
  rcases List.mem_cons.mp mem with rfl|mem
  · exact Or.inr (Or.inr (subinside (Geometry.scratchStack _ _)
      (subinside rs (inside_offset ss (d := i) hi (by decide)))))
  exact singleAccess (x := (.write,relativeAddress (fieldAddr a.b dst) i,1))
    (show writes os.profile a.b _ _ from .inl (subinside rd (inside_offset sd (d := i) hi (by decide)))) _ mem

end Quic.TPRead.X86_64
