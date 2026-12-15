def signature(n, edges):
    adj = [[] for _ in range(n)]
    for a,b in edges:
        adj[a].append(b)
        adj[b].append(a)
    def rooted(v, parent):
        return '(' + ''.join(sorted(rooted(w,v) for w in adj[v] if w != parent)) + ')'
    return min(rooted(v,-1) for v in range(n))

def trees_up_to(bound):
    current = [()]
    yield 1,current
    for n in range(2,bound+1):
        unique = {}
        for edges in current:
            for parent in range(n-1):
                new = edges + ((parent,n-1),)
                unique.setdefault(signature(n,new),new)
        current = list(unique.values())
        yield n,current
