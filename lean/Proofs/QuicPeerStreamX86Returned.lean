import Expected.QuicPeerStreamX86LookupRun
import Proofs.QuicStreamFindX86Equal
import Proofs.QuicPeerStreamX86LookupReady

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

theorem lookupChecked (os : OS) : lookupCoverage os := by
  cases os with
  | linux => exact StreamFind.X86_64.linux_equal
  | macos => exact StreamFind.X86_64.macos_equal
  | windows => exact StreamFind.X86_64.windows_equal

theorem lookupUnique {u : Cpu} (first : lookupRun a s t) (other : lookupRun a s u) : t = u := by
  obtain ⟨_,f⟩ := first
  obtain ⟨_,g⟩ := other
  exact (StreamFind.X86_64.Complete.deterministic f g).2

theorem executeLookup (o : StreamFind.X86_64.OS) (l : Load o.profile)
    (u : StreamFind.X86_64.Invocation) (cov : Equal (StreamFind.X86_64.registered o).Requirements)
    (entry : (StreamFind.X86_64.registered o).admitted l u) :
    ∃ v : StreamFind.X86_64.Invocation,
      (StreamFind.X86_64.registered o).completed l u
        (StreamFind.Registered.trace o.profile (StreamFind.X86_64.publicKey l u)) v ∧
      (StreamFind.X86_64.registered o).status v = some 0 ∧
      (StreamFind.X86_64.registered o).Output l u v ∧
      (StreamFind.X86_64.registered o).returned l u v := by
  obtain ⟨v,run⟩ := cov.terminationAndBounds.1 l u entry
  exact ⟨v,run,cov.referenceStatus _ _ _ _ entry run,
    cov.referenceOutput _ _ _ _ entry run,cov.callingConvention.2 _ _ _ _ entry run⟩

structure Returned (a : Invocation os) (s t : Cpu) : Prop where
  run : lookupRun a s t
  witness : lookupWitness a s t (StreamFind.Registered.trace os.profile (searchKey a))
  status : t.regs.rax = 0
  pc : t.rip = a.b.lookupRet os.profile
  sp : t.regs.rsp = s.regs.rsp + 8
  live : t.ms = none
  saved : StreamFind.X86_64.saved t = StreamFind.X86_64.saved s
  ambient : StreamFind.X86_64.ambient t = StreamFind.X86_64.ambient s
  mem : t.mem = s.mem.writeSize .q (a.b.lookupOut os.profile) (searchKey a).word

theorem Looking.execute (e : Loaded load a) (lease : LookupLease a) (c : Looking a s) :
    ∃ t, Returned a s t := by
  have entry := c.ready e lease
  have key := c.key e
  have cov := lookupChecked os
  have ret := lookup_link e
  have pos := e.located.lookup
  cases os with
  | linux =>
    let u := asLookup a s
    obtain ⟨v,run,status,out,pc,sp,live,saved,ambient⟩ := executeLookup .linux a.calls.lookup u cov entry
    have pk : StreamFind.X86_64.publicKey (os := .linux) a.calls.lookup u = searchKey a := key
    have mem := out.1
    refine ⟨v.cpu,?_,?_,Option.some.inj status,pc.trans ret.symm,sp,live,saved,ambient,?_⟩
    · obtain ⟨fs,complete,_⟩ := run
      rw [← pos,pk] at complete
      exact ⟨fs,complete⟩
    · rw [← pk]; exact ⟨u,v,rfl,rfl,entry,run⟩
    · rw [← pk,← c.dest]; exact mem
  | macos =>
    let u := asLookup a s
    obtain ⟨v,run,status,out,pc,sp,live,saved,ambient⟩ := executeLookup .macos a.calls.lookup u cov entry
    have pk : StreamFind.X86_64.publicKey (os := .macos) a.calls.lookup u = searchKey a := key
    have mem := out.1
    refine ⟨v.cpu,?_,?_,Option.some.inj status,pc.trans ret.symm,sp,live,saved,ambient,?_⟩
    · obtain ⟨fs,complete,_⟩ := run
      rw [← pos,pk] at complete
      exact ⟨fs,complete⟩
    · rw [← pk]; exact ⟨u,v,rfl,rfl,entry,run⟩
    · rw [← pk,← c.dest]; exact mem
  | windows =>
    let u := asLookup a s
    obtain ⟨v,run,status,out,pc,sp,live,saved,ambient⟩ := executeLookup .windows a.calls.lookup u cov entry
    have pk : StreamFind.X86_64.publicKey (os := .windows) a.calls.lookup u = searchKey a := key
    have mem := out.1
    refine ⟨v.cpu,?_,?_,Option.some.inj status,pc.trans ret.symm,sp,live,saved,ambient,?_⟩
    · obtain ⟨fs,complete,_⟩ := run
      rw [← pos,pk] at complete
      exact ⟨fs,complete⟩
    · rw [← pk]; exact ⟨u,v,rfl,rfl,entry,run⟩
    · rw [← pk,← c.dest]; exact mem

end Quic.PeerStream.X86_64
