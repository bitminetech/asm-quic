import Expected.QuicPeerStreamARM64LookupRun
import Proofs.QuicStreamFindARM64Equal
import Proofs.QuicPeerStreamARM64LookupReady

namespace Quic.PeerStream.ARM64

open Arm64
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem lookupChecked (os : OS) : lookupCoverage os := by
  cases os with
  | linux => exact StreamFind.ARM64.linux_equal
  | macos => exact StreamFind.ARM64.macos_equal
  | windows => exact StreamFind.ARM64.windows_equal

theorem lookupUnique {u : State} (first : lookupRun a s t) (other : lookupRun a s u) : t = u := by
  obtain ⟨_,f⟩ := first
  obtain ⟨_,g⟩ := other
  exact (StreamFind.ARM64.Complete.deterministic f g).2

theorem executeLookup (o : StreamFind.ARM64.OS) (l : Load o.profile)
    (u : StreamFind.ARM64.Invocation) (cov : Equal (StreamFind.ARM64.registered o).Requirements)
    (entry : (StreamFind.ARM64.registered o).admitted l u) :
    ∃ v : StreamFind.ARM64.Invocation,
      (StreamFind.ARM64.registered o).completed l u
        (StreamFind.Registered.trace o.profile (StreamFind.ARM64.publicKey l u)) v ∧
      (StreamFind.ARM64.registered o).status v = some 0 ∧
      (StreamFind.ARM64.registered o).Output l u v ∧
      (StreamFind.ARM64.registered o).returned l u v := by
  obtain ⟨v,run⟩ := cov.terminationAndBounds.1 l u entry
  exact ⟨v,run,cov.referenceStatus _ _ _ _ entry run,
    cov.referenceOutput _ _ _ _ entry run,cov.callingConvention.2 _ _ _ _ entry run⟩

structure Returned (a : Invocation os) (s t : State) : Prop where
  run : lookupRun a s t
  witness : lookupWitness a s t (StreamFind.Registered.trace os.profile (searchKey a))
  status : reg t 0 = 0
  pc : t.pc = a.b.lookupRet os.profile
  sp : t.sp = s.sp
  live : t.status = .Running
  saved : StreamFind.ARM64.saved t = StreamFind.ARM64.saved s
  ambient : StreamFind.ARM64.ambient t = StreamFind.ARM64.ambient s
  mem : t.mem = s.mem.write64 (a.b.lookupOut os.profile) (searchKey a).word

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
    have pk : StreamFind.ARM64.publicKey (os := .linux) a.calls.lookup u = searchKey a := key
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
    have pk : StreamFind.ARM64.publicKey (os := .macos) a.calls.lookup u = searchKey a := key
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
    have pk : StreamFind.ARM64.publicKey (os := .windows) a.calls.lookup u = searchKey a := key
    have mem := out.1
    refine ⟨v.cpu,?_,?_,Option.some.inj status,pc.trans ret.symm,sp,live,saved,ambient,?_⟩
    · obtain ⟨fs,complete,_⟩ := run
      rw [← pos,pk] at complete
      exact ⟨fs,complete⟩
    · rw [← pk]; exact ⟨u,v,rfl,rfl,entry,run⟩
    · rw [← pk,← c.dest]; exact mem

end Quic.PeerStream.ARM64
