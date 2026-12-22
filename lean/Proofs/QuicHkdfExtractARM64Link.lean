import Proofs.QuicHkdfExtractARM64Select
import Proofs.QuicHkdfExtractARM64Child
namespace Quic.HkdfExtract.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


open Crypto.HMACSHA256.ARM64 (routineAddress programAt localBodies shaAddress entry finish key EntryCode)
open Crypto.HKDFSHA256.ARM64 (extract extractProgram events)
open Crypto.ARM64.Imported (codeLoaded_of_cells program_code_length InstructionObservation)

theorem Entry.area (e : Entry os base s) :
    Area (hmacPC (win os) base) (bottom s) (reg s 2) := by
  refine ⟨e.stack,e.buffers.dst,e.buffers.aligned,e.buffers.apart,e.shaExtent,?_⟩
  intro p hit
  exact ⟨e.off.mp (e.shaFree p hit).1,(e.shaFree p hit).2⟩

theorem Entry.index (e : Entry os base s) (hit : within (bottom s) 1088 a) :
    ∃ i, i+1 ≤ 1200 ∧ a = spot s i := by
  unfold within at hit
  refine ⟨a.toNat-(bottom s).toNat,by omega,?_⟩
  rw [← BitVec.toNat_inj]
  unfold spot
  rw [e.stack.index (by omega)]
  omega

theorem Local.access (e : Entry os base s) (h : Local s m) :
    AccessOK (bottom s) (reg s 2) m := by
  constructor
  · intro a ha
    obtain ⟨i,fit,rfl⟩ := e.index ha
    exact h.read e fit
  · intro a ha
    obtain ⟨i,fit,rfl⟩ := e.index ha
    exact h.permit e fit
  · intro a ha
    rw [writable h.stable.keep]
    exact e.outputWrite a ha

theorem Local.loaded (e : Entry os base s) (h : Local s m)
    (r : Crypto.HMACSHA256.Routine) (mem : r ∈ localBodies) :
    (programAt r (routineAddress (hmacPC (win os) base) r)).CodeLoaded m := by
  obtain ⟨_,loaded,sep⟩ := e.crypto r mem
  apply codeLoaded_of_cells loaded
  intro i hi
  simp only [programAt,List.length_map,Array.length_toList] at hi
  exact h.unchanged _ (sep i hi).1

theorem Local.bodies (e : Entry os base s) (h : Local s t.mem) :
    EntryCode (hmacPC (win os) base) t := by
  refine ⟨h.loaded e entry (List.mem_cons_self ..),
    h.loaded e key (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
    h.loaded e finish (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))),?_⟩
  apply codeLoaded_of_cells e.shaLoaded
  intro i hi
  rw [program_code_length] at hi
  exact h.unchanged _ (e.shaFree _ (inside e.shaExtent hi)).1

def saltArg (s : State) := input s.mem.read8 (reg s 0)
def ikmArg (s : State) := input s.mem.read8 (reg s 1)

structure Linked (os : OS) (base : Address) (s t : State) : Prop where
  fixed : Local s t.mem
  prep : Prepared (hmacPC (win os) base) (bottom s) (reg s 2) t (saltArg s) (ikmArg s)
  link : t.readReg64 .lr = base+388

theorem prepared (e : Entry os base s) (fixed : Local s t.mem)
    (live : t.status = .Running) (pc : t.pc = routineAddress (hmacPC (win os) base) extract)
    (sp : t.sp = work s) (keyArg : reg t 0 = spot s 816) (msgArg : reg t 1 = spot s 872)
    (scratch : reg t 2 = spot s 928) (out : reg t 3 = reg s 2)
    (hd : Headers s t.mem) (first : Filled s.mem.read8 t.mem.read8 (reg s 0) (spot s 840))
    (second : Filled s.mem.read8 t.mem.read8 (reg s 1) (spot s 896))
    (size : t.mem.read64 (spot s 928) = 160) (link : reg t 30 = base+388) :
    Linked os base s t := by
  have loaded := fixed.loaded e extract (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  refine ⟨fixed,⟨e.area,fixed.access e,live,loaded,fixed.bodies e,pc,sp.trans (workSpot s),
    keyArg,msgArg,scratch,out,input_valid _ _,input_valid _ _,?_,?_,size⟩,link⟩
  · apply encoded hd.salt
    unfold spot
    rw [plus];exact first
  · apply encoded hd.ikm
    unfold spot
    rw [plus];exact second

end Quic.HkdfExtract.ARM64
