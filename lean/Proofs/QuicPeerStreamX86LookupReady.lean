import Proofs.QuicPeerStreamX86LookupData

namespace Quic.PeerStream.X86_64

open X86
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem Looking.layout (e : Loaded load a) (c : Looking a s) (i : Address)
    (hi : i.toNat < a.input.layout.count) :
    ∃ l : StreamAt.Layout (s.mem.readSize .q (s.regs.rdi + 928)) i,
      l.stateBase = s.regs.rdi ∧ l.stateSize = a.b.extent := by
  rw [c.tableValue e,c.arg]
  exact tableLayout a.input e.geometry i hi

theorem Looking.stack (e : Loaded load a) (c : Looking a s) :
    s.regs.rsp.toNat % 16 = 8 := by
  rw [c.sp,e.geometry.child_aligned]
  cases os <;> rfl

open Quic.HeapAlloc.Registered (offset_in)

theorem lookupByte (e : Loaded load a) (i : Nat) (hi : i < (StreamFind.image os.profile).length) :
    Executable os.profile a.b (a.calls.lookup.actualEntry + BitVec.ofNat 64 i) := by
  have good : (a.b.lookupCode os.profile).Valid := (publicSpace e).text
  have len : (StreamFind.image os.profile).length = (a.b.lookupCode os.profile).size := by
    cases os <;> rfl
  rw [len] at hi
  rw [← e.located.lookup]
  exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,offset_in good
    (a := a.b.lookup) (w := (a.b.lookupCode os.profile).size)
    ⟨Nat.le_refl _,Nat.le_refl _⟩ hi⟩

theorem lookupCanonical (e : Loaded load a) (i : Nat) (hi : i < 51) :
    canonical (a.calls.lookup.actualEntry + BitVec.ofNat 64 i) = true :=
  (e.executable _ (lookupByte e i (by cases os <;> exact hi))).2

theorem lookupSeparate (e : Loaded load a) (c : Looking a s) (i j : Nat)
    (hi : i < 8) (hj : j < 8) :
    s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rcx + BitVec.ofNat 64 j := by
  have sz : os.profile.stack = 8 := by cases os <;> rfl
  have stack : (Region.mk (a.b.childSP os.profile) 8).Valid := (publicSpace e).stack sz
  have output : (Region.mk (a.b.lookupOut os.profile) 8).Valid := (publicSpace e).output
  have sep : (Region.mk (a.b.lookupOut os.profile) 8).Disjoint ⟨a.b.childSP os.profile,os.profile.stack⟩ :=
    (publicSpace e).stackSeparated
  rw [sz] at sep
  rw [c.sp,c.dest]
  intro eq
  have onStack := offset_in stack (a := a.b.childSP os.profile) (w := 8)
    ⟨Nat.le_refl _,Nat.le_refl _⟩ hi
  rw [eq] at onStack
  exact sep _ (offset_in output ⟨Nat.le_refl _,Nat.le_refl _⟩ hj) onStack

def lookupReady : (o : OS) → Load o.profile → StreamFind.X86_64.Invocation → Prop
  | .linux, l, u => Nonempty (StreamFind.X86_64.Entry .linux l u)
  | .macos, l, u => Nonempty (StreamFind.X86_64.Entry .macos l u)
  | .windows, l, u => Nonempty (StreamFind.X86_64.Entry .windows l u)

theorem Looking.ready (e : Loaded load a) (lease : LookupLease a) (c : Looking a s) :
    lookupReady os a.calls.lookup (asLookup a s) := by
  have pc := c.pc.trans e.located.lookup
  have ext := publicSpace e
  rw [← c.key e] at ext
  have link := c.link.trans (lookup_link e)
  have aligned := (c.view.headField a.input e.geometry).aligned
  have out := outputCell e
  have sa : s.regs.rdi.toNat % 8 = 0 := by rw [c.arg]; exact e.geometry.stateAlign
  have ha : s.regs.rsi.toNat % 8 = 0 := by rw [c.head]; exact aligned
  have qa : s.regs.rdx.toNat % 8 = 0 := by rw [c.query]; exact lookupAligned e
  have da : s.regs.rcx.toNat % 8 = 0 := by rw [c.dest]; exact out.aligned
  have df : s.flags.df = false := (congrArg Prod.fst c.ambient).trans e.direction
  have canon : canonical (s.mem.readSize .q s.regs.rsp) = true := by
    rw [c.link]; exact (e.executable _ ⟨_,List.mem_cons_self,lookupInside e.geometry⟩).2
  have state : ∀ i < a.b.extent, a.readable (s.regs.rdi + BitVec.ofNat 64 i) := by
    intro i hi
    rw [c.arg]; exact (e.readable _ (.inr (.inl (offset_in e.geometry.state
      (w := a.b.extent) ⟨Nat.le_refl _,Nat.le_refl _⟩ hi)))).1
  have head : ∀ i < 8, a.readable (s.regs.rsi + BitVec.ofNat 64 i) := by
    intro i hi
    rw [c.head]; exact (e.readable _ (.inr (.inl (offset_in e.geometry.state
      (headInside e.geometry a.input.input.bounds) hi)))).1
  have query : ∀ i < 8, a.readable (s.regs.rdx + BitVec.ofNat 64 i) := by
    intro i hi
    rw [c.query]; exact (e.readable _ (.inl (offset_in e.geometry.event e.geometry.requestWords.2.1 hi))).1
  have dest : ∀ i < 8, a.writable (s.regs.rcx + BitVec.ofNat 64 i) := by
    intro i hi
    rw [c.dest]; exact (e.writable _ (.inr (.inr (offset_in e.geometry.scratch out.write hi)))).1
  have stack : ∀ i < 8, a.readable (s.regs.rsp + BitVec.ofNat 64 i) := by
    intro i hi
    have nest := e.geometry.nested
    rw [show os.profile.stack = 8 by cases os <;> rfl] at nest
    rw [c.sp]; exact (e.readable _ (.inr (.inr (offset_in e.geometry.stack (Geometry.inStack nest) hi)))).1
  cases os <;>
    exact ⟨⟨a.readable,a.writable,a.executable,c.code e lease,pc,c.live,c.valid e,c.headValue e,
      c.layout e,ext,link,canon,lookupCanonical e 13 (by decide),lookupCanonical e 45 (by decide),
      sa,ha,qa,da,c.stack e,df,state,head,query,dest,stack,
      fun i hi => (e.executable _ (lookupByte e i hi)).1,lookupSeparate e c,c.linked e⟩⟩

end Quic.PeerStream.X86_64
