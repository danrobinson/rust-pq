module
public import Chainni.Types
public import Chainportable.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
namespace ChainNiRust
abbrev hash.chain_blocks_portable := ChainPortableRust.hash.chain_blocks_portable
abbrev sha256.x86.compress_pair := ShaNiRust.sha256.x86.compress_pair
end ChainNiRust
